import 'dotenv/config';

import {
  AngularNodeAppEngine,
  createNodeRequestHandler,
  isMainModule,
  writeResponseToNodeResponse,
} from '@angular/ssr/node';
import cors from 'cors';
import express from 'express';
import helmet from 'helmet';
import bcrypt from 'bcryptjs';
import { join } from 'node:path';
import { randomInt, randomUUID } from 'node:crypto';
import { mkdir, readFile, writeFile } from 'node:fs/promises';

const browserDistFolder = join(import.meta.dirname, '../browser');

const app = express();
const angularApp = new AngularNodeAppEngine();

type OtpEntry = {
  mobile: string;
  otp: string;
  expiresAt: number;
};

type SessionEntry = {
  mobile: string;
  username: string;
  role: 'user' | 'agent';
  issuedAt: number;
};

type AuthUser = {
  username: string;
  passwordHash: string;
  mobile: string;
  role: 'user' | 'agent';
};

type FeedbackEntry = {
  username: string;
  message: string;
  createdAt: string;
};

type BookingType = 'hotel' | 'cab';

type BookingEntry = {
  id: string;
  mobile: string;
  type: BookingType;
  createdAt: string;
};

type SubscriptionEntry = {
  email: string;
  createdAt: string;
  source: 'travel-blog-video';
};

type BlogPostEntry = {
  title: string;
  slug: string;
  metaDescription: string;
  publishedOn: string;
  readTime: string;
  content: string[];
  keywords: string[];
};

type AgentRegisterEntry = {
  id: string;
  agencyName: string;
  agentName: string;
  mobile: string;
  email: string;
  city: string;
  services: string[];
  note: string;
  createdAt: string;
};

type BackupPayload = {
  authUsers: AuthUser[];
  feedbackEntries: FeedbackEntry[];
  bookingEntries: BookingEntry[];
  agentRegisterEntries: AgentRegisterEntry[];
};

type AiItineraryRequest = {
  duration: number;
  travellers: string;
  place?: string;
  interest?: string;
};

type AiTimeSlot = {
  time: string;
  activity: string;
  location: string;
  notes: string;
};

type AiCostBreakup = {
  hotel: number;
  travel: number;
  parking: number;
  sightseeing: number;
  food: number;
};

type AiDayItinerary = {
  day: number;
  title: string;
  schedule: AiTimeSlot[];
  costBreakup: AiCostBreakup;
  image: string;
  description: string;
};

const OTP_TTL_MS = 5 * 60 * 1000;
const PASSWORD_SALT_ROUNDS = 10;
const SESSION_TTL_MS = 24 * 60 * 60 * 1000;
const SESSION_CLEANUP_INTERVAL_MS = 10 * 60 * 1000;
const AUTH_COOKIE_NAME = 'pathayatra_session';
const AI_ITINERARY_API_URL = String(process.env['ITINERARY_AI_API_URL'] ?? 'https://api.openai.com/v1/chat/completions').trim();
const AI_ITINERARY_API_KEY = String(process.env['ITINERARY_AI_API_KEY'] ?? '').trim();
const AI_ITINERARY_MODEL = String(process.env['ITINERARY_AI_MODEL'] ?? 'gpt-4.1-mini').trim();
const AI_ITINERARY_TIMEOUT_MS = 12_000;
const GOOGLE_DRIVE_BLOGS_WEBHOOK_URL = String(process.env['GOOGLE_DRIVE_BLOGS_WEBHOOK_URL'] ?? '').trim();
const GOOGLE_DRIVE_BLOGS_TIMEOUT_MS = 8_000;
const GOOGLE_DRIVE_SHARED_WEBHOOK_URL = String(process.env['GOOGLE_DRIVE_SHARED_WEBHOOK_URL'] ?? '').trim();
const GOOGLE_DRIVE_SUBSCRIPTION_WEBHOOK_URL = String(process.env['GOOGLE_DRIVE_SUBSCRIPTION_WEBHOOK_URL'] ?? '').trim();
const GOOGLE_DRIVE_SUBSCRIPTION_TIMEOUT_MS = 8_000;
const GOOGLE_DRIVE_FEEDBACK_WEBHOOK_URL = String(process.env['GOOGLE_DRIVE_FEEDBACK_WEBHOOK_URL'] ?? '').trim();
const GOOGLE_DRIVE_FEEDBACK_TIMEOUT_MS = 8_000;
const GOOGLE_DRIVE_STRICT_MODE = /^(1|true|yes)$/i.test(String(process.env['GOOGLE_DRIVE_STRICT_MODE'] ?? '').trim());
const ODISHA_DISTRICTS = new Set<string>([
  'angul',
  'balangir',
  'balasore',
  'bargarh',
  'bhadrak',
  'boudh',
  'cuttack',
  'deogarh',
  'dhenkanal',
  'gajapati',
  'ganjam',
  'jagatsinghpur',
  'jajpur',
  'jharsuguda',
  'kalahandi',
  'kandhamal',
  'kendrapara',
  'kendujhar',
  'khordha',
  'koraput',
  'malkangiri',
  'mayurbhanj',
  'nabarangpur',
  'nayagarh',
  'nuapada',
  'puri',
  'rayagada',
  'sambalpur',
  'sonepur',
  'sundargarh',
]);
const otpStore = new Map<string, OtpEntry>();
const sessionStore = new Map<string, SessionEntry>();
const rateLimitStore = new Map<string, { count: number; resetAt: number }>();
const privateDataDir = join(process.cwd(), 'server-data');
const feedbackFilePath = join(privateDataDir, 'feedback-data.json');
const bookingsFilePath = join(privateDataDir, 'booking-history.json');
const authUsersFilePath = join(privateDataDir, 'auth-users.json');
const agentRegisterFilePath = join(privateDataDir, 'agent-register.json');
const subscriptionsFilePath = join(privateDataDir, 'travel-subscribers.json');
const sourceBlogPostsFilePath = join(process.cwd(), 'src/assets/data/blog-posts.json');
const distBlogPostsFilePath = join(browserDistFolder, 'data/blog-posts.json');

const isProduction = process.env['NODE_ENV'] === 'production';
const configuredOrigins = new Set(
  String(process.env['CORS_ALLOWED_ORIGINS'] ?? '')
    .split(',')
    .map((origin) => origin.trim())
    .filter((origin) => origin.length > 0),
);

function isSessionExpired(session: SessionEntry): boolean {
  return Date.now() - session.issuedAt > SESSION_TTL_MS;
}

function cleanupExpiredSessions(): void {
  for (const [token, session] of sessionStore.entries()) {
    if (isSessionExpired(session)) {
      sessionStore.delete(token);
    }
  }
}

function getBearerToken(req: express.Request): string {
  const authHeader = String(req.headers['authorization'] ?? '');
  if (!authHeader.startsWith('Bearer ')) {
    return '';
  }
  return authHeader.slice(7).trim();
}

function getCookieValue(req: express.Request, name: string): string {
  const cookieHeader = String(req.headers['cookie'] ?? '');
  if (!cookieHeader) {
    return '';
  }

  const cookies = cookieHeader.split(';').map((item) => item.trim());
  for (const cookie of cookies) {
    if (!cookie.startsWith(`${name}=`)) {
      continue;
    }
    return decodeURIComponent(cookie.slice(name.length + 1));
  }

  return '';
}

function getSessionTokenFromRequest(req: express.Request): string {
  return getBearerToken(req) || getCookieValue(req, AUTH_COOKIE_NAME);
}

function toBoundedText(value: unknown, fallback: string): string {
  const text = typeof value === 'string' ? value.trim() : '';
  return text.length > 0 ? text.slice(0, 80) : fallback;
}

function toPositiveNumber(value: unknown): number {
  const parsed = Number(value);
  return Number.isFinite(parsed) && parsed > 0 ? parsed : 0;
}

function isValidEmail(email: string): boolean {
  return /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email);
}

function normalizeBlogPosts(payload: unknown, limit = 200): BlogPostEntry[] {
  const candidate = payload as { posts?: unknown; blogPosts?: unknown } | null;
  const records = Array.isArray(payload)
    ? payload
    : Array.isArray(candidate?.posts)
      ? candidate.posts
      : Array.isArray(candidate?.blogPosts)
        ? candidate.blogPosts
        : [];

  return records
    .filter((item) => {
      if (!item || typeof item !== 'object') {
        return false;
      }

      const blog = item as Record<string, unknown>;
      return typeof blog['title'] === 'string'
        && typeof blog['slug'] === 'string'
        && typeof blog['metaDescription'] === 'string'
        && typeof blog['publishedOn'] === 'string'
        && typeof blog['readTime'] === 'string'
        && Array.isArray(blog['content'])
        && (blog['content'] as unknown[]).every((paragraph) => typeof paragraph === 'string')
        && Array.isArray(blog['keywords'])
        && (blog['keywords'] as unknown[]).every((keyword) => typeof keyword === 'string');
    })
    .map((item) => {
      const blog = item as Record<string, unknown>;
      return {
        title: String(blog['title']).trim().slice(0, 180),
        slug: String(blog['slug']).trim().toLowerCase().slice(0, 180),
        metaDescription: String(blog['metaDescription']).trim().slice(0, 320),
        publishedOn: String(blog['publishedOn']).trim().slice(0, 80),
        readTime: String(blog['readTime']).trim().slice(0, 40),
        content: (blog['content'] as string[]).map((paragraph) => paragraph.trim()).filter(Boolean).slice(0, 100),
        keywords: (blog['keywords'] as string[]).map((keyword) => keyword.trim()).filter(Boolean).slice(0, 30),
      };
    })
    .filter((blog) => blog.title && blog.slug && blog.metaDescription && blog.content.length > 0)
    .slice(0, limit);
}

type GoogleDriveResource = 'feedback' | 'subscriptions' | 'blogs';

function buildGoogleDriveWebhookUrl(baseUrl: string, resource: GoogleDriveResource): string {
  try {
    const parsed = new URL(baseUrl);
    parsed.searchParams.set('resource', resource);
    return parsed.toString();
  } catch {
    return baseUrl;
  }
}

function resolveFeedbackWebhookUrl(): string {
  if (GOOGLE_DRIVE_SHARED_WEBHOOK_URL) {
    return buildGoogleDriveWebhookUrl(GOOGLE_DRIVE_SHARED_WEBHOOK_URL, 'feedback');
  }
  return GOOGLE_DRIVE_FEEDBACK_WEBHOOK_URL;
}

function resolveSubscriptionWebhookUrl(): string {
  if (GOOGLE_DRIVE_SHARED_WEBHOOK_URL) {
    return buildGoogleDriveWebhookUrl(GOOGLE_DRIVE_SHARED_WEBHOOK_URL, 'subscriptions');
  }
  return GOOGLE_DRIVE_SUBSCRIPTION_WEBHOOK_URL;
}

function resolveBlogsWebhookUrl(): string {
  if (GOOGLE_DRIVE_SHARED_WEBHOOK_URL) {
    return buildGoogleDriveWebhookUrl(GOOGLE_DRIVE_SHARED_WEBHOOK_URL, 'blogs');
  }
  return GOOGLE_DRIVE_BLOGS_WEBHOOK_URL;
}

const resolvedFeedbackWebhookUrl = resolveFeedbackWebhookUrl();
const resolvedSubscriptionWebhookUrl = resolveSubscriptionWebhookUrl();

if (GOOGLE_DRIVE_STRICT_MODE && (!resolvedFeedbackWebhookUrl || !resolvedSubscriptionWebhookUrl)) {
  throw new Error('GOOGLE_DRIVE_STRICT_MODE is enabled, but feedback/subscription webhook URL is missing. Configure GOOGLE_DRIVE_SHARED_WEBHOOK_URL or both individual webhook URLs.');
}

function isValidAiTimeSlot(slot: unknown): slot is AiTimeSlot {
  if (!slot || typeof slot !== 'object') {
    return false;
  }

  const candidate = slot as Partial<AiTimeSlot>;
  return typeof candidate.time === 'string'
    && typeof candidate.activity === 'string'
    && typeof candidate.location === 'string'
    && typeof candidate.notes === 'string';
}

function isValidAiCostBreakup(costBreakup: unknown): costBreakup is AiCostBreakup {
  if (!costBreakup || typeof costBreakup !== 'object') {
    return false;
  }

  const candidate = costBreakup as Partial<AiCostBreakup>;
  return typeof candidate.hotel === 'number'
    && typeof candidate.travel === 'number'
    && typeof candidate.parking === 'number'
    && typeof candidate.sightseeing === 'number'
    && typeof candidate.food === 'number';
}

function isValidAiDayItinerary(day: unknown): day is AiDayItinerary {
  if (!day || typeof day !== 'object') {
    return false;
  }

  const candidate = day as Partial<AiDayItinerary>;
  return typeof candidate.day === 'number'
    && typeof candidate.title === 'string'
    && Array.isArray(candidate.schedule)
    && candidate.schedule.every((slot) => isValidAiTimeSlot(slot))
    && isValidAiCostBreakup(candidate.costBreakup)
    && typeof candidate.image === 'string'
    && typeof candidate.description === 'string';
}

function extractFirstJsonObject(content: string): string {
  const fencedMatch = content.match(/```(?:json)?\s*([\s\S]*?)```/i);
  if (fencedMatch?.[1]) {
    return fencedMatch[1].trim();
  }

  const firstBrace = content.indexOf('{');
  const lastBrace = content.lastIndexOf('}');
  if (firstBrace >= 0 && lastBrace > firstBrace) {
    return content.slice(firstBrace, lastBrace + 1).trim();
  }

  return content.trim();
}

function normalizeAiDays(payload: unknown): AiDayItinerary[] {
  if (Array.isArray(payload) && payload.every((day) => isValidAiDayItinerary(day))) {
    return payload;
  }

  if (!payload || typeof payload !== 'object') {
    return [];
  }

  const candidate = payload as { itinerary?: unknown; days?: unknown };
  if (Array.isArray(candidate.itinerary) && candidate.itinerary.every((day) => isValidAiDayItinerary(day))) {
    return candidate.itinerary;
  }

  if (Array.isArray(candidate.days) && candidate.days.every((day) => isValidAiDayItinerary(day))) {
    return candidate.days;
  }

  return [];
}

function buildFallbackAiDays(duration: number, place: string, interest: string): AiDayItinerary[] {
  const attractionByInterest: Record<string, string> = {
    temples: 'Jagannath Temple and Gundicha Temple trail',
    beaches: 'Puri Beach and Chandrabhaga Beach leisure',
    'food and culture': 'Grand Road food walk and Raghurajpur craft village',
    mixed: 'Temple darshan, beach sunset, and local market walk',
  };

  const normalizedInterest = interest.toLowerCase();
  const normalizedPlace = place.toLowerCase();
  const highlight = attractionByInterest[normalizedInterest] ?? attractionByInterest['mixed'];
  const days: AiDayItinerary[] = [];

  for (let dayNumber = 1; dayNumber <= duration; dayNumber++) {
    const hotel = dayNumber === 1 ? 1800 : 1700;
    const travel = 900 + (dayNumber * 120);
    const parking = 200 + (dayNumber * 20);
    const sightseeing = 450 + (dayNumber * 60);
    const food = 650 + (dayNumber * 40);

    days.push({
      day: dayNumber,
      title: `Day ${dayNumber}: Puri curated ${normalizedInterest || 'mixed'} experiences`,
      description: `A balanced day plan for ${normalizedPlace || 'puri'} focused on ${highlight}.`,
      image: '/images/puri-beach.jpg',
      schedule: [
        {
          time: '07:00 AM',
          activity: 'Start with breakfast and briefing',
          location: 'Hotel lobby',
          notes: 'Carry water and ID proof',
        },
        {
          time: '09:00 AM',
          activity: highlight,
          location: 'Puri and nearby',
          notes: 'Local guide support included',
        },
        {
          time: '01:00 PM',
          activity: 'Lunch break',
          location: 'Local restaurant',
          notes: 'Veg and non-veg options available',
        },
        {
          time: '04:30 PM',
          activity: 'Evening sightseeing and photo stop',
          location: 'Popular city points',
          notes: 'Relaxed pace with buffer time',
        },
      ],
      costBreakup: {
        hotel,
        travel,
        parking,
        sightseeing,
        food,
      },
    });
  }

  return days;
}

function setAuthCookie(res: express.Response, token: string): void {
  res.cookie(AUTH_COOKIE_NAME, token, {
    httpOnly: true,
    secure: isProduction,
    sameSite: 'lax',
    maxAge: SESSION_TTL_MS,
    path: '/',
  });
}

function clearAuthCookie(res: express.Response): void {
  res.clearCookie(AUTH_COOKIE_NAME, {
    httpOnly: true,
    secure: isProduction,
    sameSite: 'lax',
    path: '/',
  });
}

function enforceRateLimit(
  req: express.Request,
  res: express.Response,
  keyPrefix: string,
  windowMs: number,
  maxRequests: number,
): boolean {
  const clientKey = req.ip || 'unknown';
  const key = `${keyPrefix}:${clientKey}`;
  const now = Date.now();
  const current = rateLimitStore.get(key);

  if (!current || now > current.resetAt) {
    rateLimitStore.set(key, {
      count: 1,
      resetAt: now + windowMs,
    });
    return false;
  }

  if (current.count >= maxRequests) {
    res.status(429).json({
      success: false,
      message: 'Too many requests. Please try again later.',
    });
    return true;
  }

  current.count += 1;
  rateLimitStore.set(key, current);
  return false;
}

async function readFeedbackEntries(): Promise<FeedbackEntry[]> {
  try {
    const content = await readFile(feedbackFilePath, 'utf-8');
    const parsed = JSON.parse(content) as unknown;
    return normalizeFeedbackEntries(parsed);
  } catch {
    return [];
  }
}

async function readLocalBlogPosts(): Promise<BlogPostEntry[]> {
  const candidatePaths = [sourceBlogPostsFilePath, distBlogPostsFilePath];

  for (const candidatePath of candidatePaths) {
    try {
      const content = await readFile(candidatePath, 'utf-8');
      const parsed = JSON.parse(content) as unknown;
      const normalized = normalizeBlogPosts(parsed);
      if (normalized.length > 0) {
        return normalized;
      }
    } catch {
      // Try next candidate path.
    }
  }

  return [];
}

async function readBlogPostsFromGoogleDrive(): Promise<BlogPostEntry[] | null> {
  const blogsWebhookUrl = resolveBlogsWebhookUrl();
  if (!blogsWebhookUrl) {
    return null;
  }

  const response = await fetch(blogsWebhookUrl, {
    method: 'GET',
    signal: AbortSignal.timeout(GOOGLE_DRIVE_BLOGS_TIMEOUT_MS),
  });

  if (!response.ok) {
    throw new Error(`Google Drive blog fetch failed with status ${response.status}.`);
  }

  const payload = await response.json() as unknown;
  return normalizeBlogPosts(payload);
}

async function readBlogPostsWithFallback(): Promise<BlogPostEntry[]> {
  try {
    const fromGoogleDrive = await readBlogPostsFromGoogleDrive();
    if (fromGoogleDrive && fromGoogleDrive.length > 0) {
      return fromGoogleDrive;
    }
  } catch (error) {
    if (!isProduction) {
      console.error('Google Drive blog fetch failed, falling back to local file:', error);
    }
  }

  return readLocalBlogPosts();
}

async function writeFeedbackEntries(entries: FeedbackEntry[]): Promise<void> {
  await mkdir(privateDataDir, { recursive: true });
  await writeFile(feedbackFilePath, `${JSON.stringify(entries, null, 2)}\n`, 'utf-8');
}

function normalizeFeedbackEntries(payload: unknown, limit = 20): FeedbackEntry[] {
  if (!Array.isArray(payload)) {
    return [];
  }

  return payload
    .filter((item) => {
      if (!item || typeof item !== 'object') {
        return false;
      }
      const candidate = item as Record<string, unknown>;
      return typeof candidate['message'] === 'string' && typeof candidate['createdAt'] === 'string';
    })
    .map((item) => {
      const candidate = item as Record<string, unknown>;
      const username = typeof candidate['username'] === 'string' && candidate['username'].trim().length > 0
        ? candidate['username'].trim()
        : 'Guest';
      return {
        username,
        message: String(candidate['message']),
        createdAt: String(candidate['createdAt']),
      };
    })
    .slice(0, limit);
}

async function readFeedbackEntriesFromGoogleDrive(): Promise<FeedbackEntry[] | null> {
  const feedbackWebhookUrl = resolveFeedbackWebhookUrl();
  if (!feedbackWebhookUrl) {
    return null;
  }

  const response = await fetch(feedbackWebhookUrl, {
    method: 'GET',
    signal: AbortSignal.timeout(GOOGLE_DRIVE_FEEDBACK_TIMEOUT_MS),
  });

  if (!response.ok) {
    throw new Error(`Google Drive feedback fetch failed with status ${response.status}.`);
  }

  const payload = await response.json() as unknown;
  if (Array.isArray(payload)) {
    return normalizeFeedbackEntries(payload);
  }

  if (payload && typeof payload === 'object') {
    const candidate = payload as { entries?: unknown; feedbackEntries?: unknown };
    if (Array.isArray(candidate.entries)) {
      return normalizeFeedbackEntries(candidate.entries);
    }
    if (Array.isArray(candidate.feedbackEntries)) {
      return normalizeFeedbackEntries(candidate.feedbackEntries);
    }
  }

  return [];
}

async function appendFeedbackToGoogleDrive(entry: FeedbackEntry): Promise<boolean> {
  const feedbackWebhookUrl = resolveFeedbackWebhookUrl();
  if (!feedbackWebhookUrl) {
    return false;
  }

  const response = await fetch(feedbackWebhookUrl, {
    method: 'POST',
    headers: {
      'Content-Type': 'application/json',
    },
    body: JSON.stringify(entry),
    signal: AbortSignal.timeout(GOOGLE_DRIVE_FEEDBACK_TIMEOUT_MS),
  });

  if (!response.ok) {
    throw new Error(`Google Drive feedback append failed with status ${response.status}.`);
  }

  return true;
}

async function readFeedbackEntriesWithFallback(): Promise<FeedbackEntry[]> {
  try {
    const fromGoogleDrive = await readFeedbackEntriesFromGoogleDrive();
    if (fromGoogleDrive) {
      return fromGoogleDrive;
    }
  } catch (error) {
    if (!isProduction) {
      console.error('Google Drive feedback fetch failed, falling back to local file:', error);
    }

    if (GOOGLE_DRIVE_STRICT_MODE && resolveFeedbackWebhookUrl()) {
      throw error;
    }
  }

  return readFeedbackEntries();
}

async function readBookingEntries(): Promise<BookingEntry[]> {
  try {
    const content = await readFile(bookingsFilePath, 'utf-8');
    const parsed = JSON.parse(content) as unknown;
    if (!Array.isArray(parsed)) {
      return [];
    }

    return parsed.filter((item): item is BookingEntry => {
      if (!item || typeof item !== 'object') {
        return false;
      }
      const candidate = item as Record<string, unknown>;
      return typeof candidate['id'] === 'string'
        && typeof candidate['mobile'] === 'string'
        && (candidate['type'] === 'hotel' || candidate['type'] === 'cab')
        && typeof candidate['createdAt'] === 'string';
    });
  } catch {
    return [];
  }
}

async function writeBookingEntries(entries: BookingEntry[]): Promise<void> {
  await mkdir(privateDataDir, { recursive: true });
  await writeFile(bookingsFilePath, `${JSON.stringify(entries, null, 2)}\n`, 'utf-8');
}

async function readSubscriptionEntries(): Promise<SubscriptionEntry[]> {
  try {
    const content = await readFile(subscriptionsFilePath, 'utf-8');
    const parsed = JSON.parse(content) as unknown;
    if (!Array.isArray(parsed)) {
      return [];
    }

    return parsed.filter((item): item is SubscriptionEntry => {
      if (!item || typeof item !== 'object') {
        return false;
      }

      const candidate = item as Record<string, unknown>;
      return typeof candidate['email'] === 'string'
        && typeof candidate['createdAt'] === 'string'
        && candidate['source'] === 'travel-blog-video';
    });
  } catch {
    return [];
  }
}

async function writeSubscriptionEntries(entries: SubscriptionEntry[]): Promise<void> {
  await mkdir(privateDataDir, { recursive: true });
  await writeFile(subscriptionsFilePath, `${JSON.stringify(entries, null, 2)}\n`, 'utf-8');
}

async function syncSubscriptionToGoogleDrive(entry: SubscriptionEntry): Promise<boolean> {
  const subscriptionWebhookUrl = resolveSubscriptionWebhookUrl();
  if (!subscriptionWebhookUrl) {
    return false;
  }

  const response = await fetch(subscriptionWebhookUrl, {
    method: 'POST',
    headers: {
      'Content-Type': 'application/json',
    },
    body: JSON.stringify(entry),
    signal: AbortSignal.timeout(GOOGLE_DRIVE_SUBSCRIPTION_TIMEOUT_MS),
  });

  if (!response.ok) {
    throw new Error(`Google Drive webhook returned ${response.status}.`);
  }

  return true;
}

async function readAgentRegisterEntries(): Promise<AgentRegisterEntry[]> {
  try {
    const content = await readFile(agentRegisterFilePath, 'utf-8');
    const parsed = JSON.parse(content) as unknown;
    if (!Array.isArray(parsed)) {
      return [];
    }

    return parsed.filter((item): item is AgentRegisterEntry => {
      if (!item || typeof item !== 'object') {
        return false;
      }

      const candidate = item as Record<string, unknown>;
      return typeof candidate['id'] === 'string'
        && typeof candidate['agencyName'] === 'string'
        && typeof candidate['agentName'] === 'string'
        && typeof candidate['mobile'] === 'string'
        && typeof candidate['email'] === 'string'
        && typeof candidate['city'] === 'string'
        && Array.isArray(candidate['services'])
        && typeof candidate['note'] === 'string'
        && typeof candidate['createdAt'] === 'string';
    });
  } catch {
    return [];
  }
}

async function writeAgentRegisterEntries(entries: AgentRegisterEntry[]): Promise<void> {
  await mkdir(privateDataDir, { recursive: true });
  await writeFile(agentRegisterFilePath, `${JSON.stringify(entries, null, 2)}\n`, 'utf-8');
}

async function readAuthUsers(): Promise<AuthUser[]> {
  try {
    const content = await readFile(authUsersFilePath, 'utf-8');
    const parsed = JSON.parse(content) as unknown;
    if (!Array.isArray(parsed)) {
      return [];
    }

    let hasLegacyPasswords = false;
    const users = await Promise.all(parsed.map(async (item): Promise<AuthUser | null> => {
      if (!item || typeof item !== 'object') {
        return null;
      }
      const candidate = item as Record<string, unknown>;
      const username = typeof candidate['username'] === 'string' ? candidate['username'].trim() : '';
      const mobile = typeof candidate['mobile'] === 'string' ? candidate['mobile'].trim() : '';
      const role = candidate['role'] === 'user' || candidate['role'] === 'agent' ? candidate['role'] : null;

      if (!username || !mobile || !role) {
        return null;
      }

      if (typeof candidate['passwordHash'] === 'string' && candidate['passwordHash'].trim().length > 0) {
        return {
          username,
          passwordHash: candidate['passwordHash'].trim(),
          mobile,
          role,
        };
      }

      if (typeof candidate['password'] === 'string' && candidate['password'].length > 0) {
        hasLegacyPasswords = true;
        return {
          username,
          passwordHash: await bcrypt.hash(candidate['password'], PASSWORD_SALT_ROUNDS),
          mobile,
          role,
        };
      }

      return null;
    }));

    const normalizedUsers = users.filter((user): user is AuthUser => user !== null);

    if (hasLegacyPasswords && normalizedUsers.length > 0) {
      await writeAuthUsers(normalizedUsers);
    }

    return normalizedUsers;
  } catch {
    return [];
  }
}

async function writeAuthUsers(users: AuthUser[]): Promise<void> {
  await mkdir(privateDataDir, { recursive: true });
  await writeFile(authUsersFilePath, `${JSON.stringify(users, null, 2)}\n`, 'utf-8');
}

function resolveSessionFromRequest(req: express.Request): SessionEntry | null {
  const token = getSessionTokenFromRequest(req);
  if (!token) {
    return null;
  }

  const session = sessionStore.get(token) ?? null;
  if (!session) {
    return null;
  }

  if (isSessionExpired(session)) {
    sessionStore.delete(token);
    return null;
  }

  return session;
}

async function resolveSessionRole(session: SessionEntry): Promise<'user' | 'agent'> {
  if (session.role === 'agent' || session.role === 'user') {
    return session.role;
  }

  const users = await readAuthUsers();
  const matched = users.find((candidate) =>
    candidate.username.toLowerCase() === session.username.toLowerCase() || candidate.mobile === session.mobile,
  );

  return matched?.role ?? 'user';
}

async function isAdminRequest(req: express.Request): Promise<boolean> {
  const session = resolveSessionFromRequest(req);
  if (!session) {
    return false;
  }

  const role = await resolveSessionRole(session);
  return role === 'agent';
}

app.use(helmet({
  contentSecurityPolicy: {
    useDefaults: true,
    directives: {
      'script-src': [
        "'self'",
        "'unsafe-inline'",
        'https://www.googletagmanager.com',
      ],
      'connect-src': [
        "'self'",
        'https://www.google-analytics.com',
        'https://region1.google-analytics.com',
      ],
      'img-src': [
        "'self'",
        'data:',
        'https://www.google-analytics.com',
      ],
    },
  },
}));
app.use(cors({
  origin: (origin, callback) => {
    if (!origin) {
      callback(null, true);
      return;
    }

    if (configuredOrigins.has(origin)) {
      callback(null, true);
      return;
    }

    if (!isProduction && /^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?$/i.test(origin)) {
      callback(null, true);
      return;
    }

    callback(new Error('Not allowed by CORS'));
  },
  credentials: true,
}));
app.use(express.json({ limit: '20kb' }));

const sessionCleanupTimer = setInterval(cleanupExpiredSessions, SESSION_CLEANUP_INTERVAL_MS);
sessionCleanupTimer.unref();

app.post('/api/ai/itinerary', async (req, res) => {
  if (enforceRateLimit(req, res, 'ai-itinerary-post', 60_000, 20)) {
    return;
  }

  const body = req.body as Partial<AiItineraryRequest> | undefined;
  const duration = Number(body?.duration);
  const travellers = toBoundedText(body?.travellers, '2 Adults');
  const place = toBoundedText(body?.place, 'Puri');
  const interest = toBoundedText(body?.interest, 'Mixed');
  const normalizedPlace = place.toLowerCase();

  if (!Number.isInteger(duration) || duration < 2 || duration > 5) {
    return res.status(400).json({
      success: false,
      message: 'Duration must be between 2 and 5 days.',
    });
  }

  if (!ODISHA_DISTRICTS.has(normalizedPlace)) {
    return res.status(400).json({
      success: false,
      message: 'Place must be a valid Odisha district.',
    });
  }

  if (!AI_ITINERARY_API_KEY) {
    return res.status(503).json({
      success: false,
      message: 'AI itinerary provider is not configured.',
      itinerary: buildFallbackAiDays(duration, place, interest),
    });
  }

  const userPrompt = `Generate a ${duration}-day ${place} itinerary for ${travellers} with focus on ${interest}.`;

  try {
    const response = await fetch(AI_ITINERARY_API_URL, {
      method: 'POST',
      headers: {
        'Content-Type': 'application/json',
        Authorization: `Bearer ${AI_ITINERARY_API_KEY}`,
      },
      body: JSON.stringify({
        model: AI_ITINERARY_MODEL,
        temperature: 0.4,
        response_format: { type: 'json_object' },
        messages: [
          {
            role: 'system',
            content: 'Return only valid JSON. Format: {"itinerary": DayItinerary[]}. Each day needs day,title,description,image,schedule,costBreakup.',
          },
          {
            role: 'user',
            content: `${userPrompt} Use concise Indian travel context and realistic costs in INR.`,
          },
        ],
      }),
      signal: AbortSignal.timeout(AI_ITINERARY_TIMEOUT_MS),
    });

    if (!response.ok) {
      return res.status(502).json({
        success: false,
        message: 'AI provider error.',
        itinerary: buildFallbackAiDays(duration, place, interest),
      });
    }

    const payload = await response.json() as {
      choices?: Array<{
        message?: {
          content?: string;
        };
      }>;
    };

    const modelText = String(payload.choices?.[0]?.message?.content ?? '').trim();
    if (!modelText) {
      return res.status(502).json({
        success: false,
        message: 'AI itinerary response was empty.',
        itinerary: buildFallbackAiDays(duration, place, interest),
      });
    }

    const jsonText = extractFirstJsonObject(modelText);
    const parsed = JSON.parse(jsonText) as unknown;
    const normalizedDays = normalizeAiDays(parsed);
    if (normalizedDays.length === 0) {
      return res.status(502).json({
        success: false,
        message: 'AI itinerary format was invalid.',
        itinerary: buildFallbackAiDays(duration, place, interest),
      });
    }

    const sanitizedDays = normalizedDays
      .slice(0, duration)
      .map((day, index) => ({
        day: index + 1,
        title: day.title.trim().slice(0, 120),
        description: day.description.trim().slice(0, 260),
        image: day.image.startsWith('/') ? day.image : '/images/puri-beach.jpg',
        schedule: day.schedule.slice(0, 8).map((slot) => ({
          time: slot.time.trim().slice(0, 40),
          activity: slot.activity.trim().slice(0, 140),
          location: slot.location.trim().slice(0, 100),
          notes: slot.notes.trim().slice(0, 160),
        })),
        costBreakup: {
          hotel: toPositiveNumber(day.costBreakup.hotel),
          travel: toPositiveNumber(day.costBreakup.travel),
          parking: toPositiveNumber(day.costBreakup.parking),
          sightseeing: toPositiveNumber(day.costBreakup.sightseeing),
          food: toPositiveNumber(day.costBreakup.food),
        },
      }));

    return res.json({
      success: true,
      itinerary: sanitizedDays,
      source: 'ai',
    });
  } catch {
    return res.status(502).json({
      success: false,
      message: 'Unable to generate AI itinerary right now.',
      itinerary: buildFallbackAiDays(duration, place, interest),
    });
  }
});

app.get('/api/blog-posts', async (_req, res) => {
  try {
    const posts = await readBlogPostsWithFallback();
    return res.json(posts);
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to load blog posts.',
    });
  }
});

app.get('/api/feedback', async (_req, res) => {
  try {
    const entries = await readFeedbackEntriesWithFallback();
    return res.json(entries);
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to load feedback entries.',
    });
  }
});

app.post('/api/feedback', async (req, res) => {
  if (enforceRateLimit(req, res, 'feedback-post', 60_000, 12)) {
    return;
  }

  const message = String(req.body?.message ?? '').trim();
  if (!message) {
    return res.status(400).json({
      success: false,
      message: 'Feedback message is required.',
    });
  }

  if (message.length > 1000) {
    return res.status(400).json({
      success: false,
      message: 'Feedback message is too long.',
    });
  }

  try {
    const session = resolveSessionFromRequest(req);
    if (!session) {
      return res.status(401).json({
        success: false,
        message: 'Login required to submit feedback.',
      });
    }

    const nextEntry: FeedbackEntry = {
      username: session.username,
      message,
      createdAt: new Date().toISOString(),
    };

    if (resolveFeedbackWebhookUrl()) {
      try {
        await appendFeedbackToGoogleDrive(nextEntry);
        const latest = await readFeedbackEntriesWithFallback();
        return res.status(201).json(latest);
      } catch (error) {
        if (!isProduction) {
          console.error('Google Drive feedback write failed, falling back to local file:', error);
        }

        if (GOOGLE_DRIVE_STRICT_MODE) {
          return res.status(502).json({
            success: false,
            message: 'Unable to store feedback in Google Drive right now.',
          });
        }
      }
    }

    const existing = await readFeedbackEntries();
    const updated = [nextEntry, ...existing].slice(0, 20);
    await writeFeedbackEntries(updated);
    return res.status(201).json(updated);
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to save feedback entry.',
    });
  }
});

app.post('/api/subscriptions', async (req, res) => {
  if (enforceRateLimit(req, res, 'subscription-post', 60_000, 20)) {
    return;
  }

  const email = String(req.body?.email ?? '').trim().toLowerCase();
  if (!email || !isValidEmail(email) || email.length > 120) {
    return res.status(400).json({
      success: false,
      message: 'Please provide a valid email address.',
    });
  }

  try {
    const existing = await readSubscriptionEntries();
    const alreadySubscribed = existing.some((entry) => entry.email.toLowerCase() === email);

    if (alreadySubscribed) {
      return res.json({
        success: true,
        message: 'This email is already subscribed.',
      });
    }

    const nextEntry: SubscriptionEntry = {
      email,
      createdAt: new Date().toISOString(),
      source: 'travel-blog-video',
    };

    const updated = [nextEntry, ...existing].slice(0, 2000);
    await writeSubscriptionEntries(updated);

    let syncedToGoogleDrive = false;
    try {
      syncedToGoogleDrive = await syncSubscriptionToGoogleDrive(nextEntry);
    } catch (error) {
      if (!isProduction) {
        console.error('Google Drive sync failed for subscription:', error);
      }

      if (GOOGLE_DRIVE_STRICT_MODE && resolveSubscriptionWebhookUrl()) {
        return res.status(502).json({
          success: false,
          message: 'Unable to store subscription in Google Drive right now.',
        });
      }
    }

    return res.status(201).json({
      success: true,
      message: syncedToGoogleDrive
        ? 'Subscribed successfully. Email was sent to Google Drive.'
        : 'Subscribed successfully. Email saved on server.',
      syncedToGoogleDrive,
      entry: nextEntry,
    });
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to save subscription email.',
    });
  }
});

app.post('/api/auth/send-otp', (req, res) => {
  if (enforceRateLimit(req, res, 'auth-send-otp', 60_000, 6)) {
    return;
  }

  const mobile = String(req.body?.mobile ?? '').trim();
  if (!/^\d{10}$/.test(mobile)) {
    return res.status(400).json({
      success: false,
      message: 'Please provide a valid 10-digit mobile number.',
    });
  }

  const requestId = randomUUID();
  const otp = String(randomInt(100000, 1000000));
  otpStore.set(requestId, {
    mobile,
    otp,
    expiresAt: Date.now() + OTP_TTL_MS,
  });

  if (!isProduction) {
    console.log(`[OTP] requestId=${requestId} issued for +91${mobile}`);
  }

  const allowDebugOtp = !isProduction && process.env['ENABLE_DEBUG_OTP'] === 'true';
  const debugOtp = allowDebugOtp ? otp : undefined;

  return res.json({
    success: true,
    requestId,
    message: `OTP sent to +91 ${mobile}.`,
    debugOtp,
  });
});

app.post('/api/auth/verify-otp', async (req, res) => {
  if (enforceRateLimit(req, res, 'auth-verify-otp', 60_000, 10)) {
    return;
  }

  const mobile = String(req.body?.mobile ?? '').trim();
  const otp = String(req.body?.otp ?? '').trim();
  const requestId = String(req.body?.requestId ?? '').trim();

  if (!/^\d{10}$/.test(mobile) || !/^\d{4,6}$/.test(otp) || !requestId) {
    return res.status(400).json({
      success: false,
      message: 'Invalid OTP verification request.',
    });
  }

  const entry = otpStore.get(requestId);
  if (entry?.mobile !== mobile) {
    return res.status(401).json({
      success: false,
      message: 'OTP session is invalid. Please request a new OTP.',
    });
  }

  if (Date.now() > entry.expiresAt) {
    otpStore.delete(requestId);
    return res.status(401).json({
      success: false,
      message: 'OTP has expired. Please request a new OTP.',
    });
  }

  if (entry.otp !== otp) {
    return res.status(401).json({
      success: false,
      message: 'Incorrect OTP. Please try again.',
    });
  }

  otpStore.delete(requestId);
  const users = await readAuthUsers();
  const matchedUser = users.find((candidate) => candidate.mobile === mobile);
  const resolvedUsername = matchedUser?.username ?? `user-${mobile.slice(-4)}`;
  const token = randomUUID();
  sessionStore.set(token, {
    mobile,
    username: resolvedUsername,
    role: matchedUser?.role ?? 'user',
    issuedAt: Date.now(),
  });
  setAuthCookie(res, token);

  return res.json({
    success: true,
    token,
    username: resolvedUsername,
    message: 'Login successful. Welcome to PathaYatra!',
  });
});

app.post('/api/auth/login', async (req, res) => {
  if (enforceRateLimit(req, res, 'auth-password-login', 60_000, 10)) {
    return;
  }

  const username = String(req.body?.username ?? '').trim();
  const password = String(req.body?.password ?? '');
  const role = String(req.body?.role ?? '').trim().toLowerCase();

  if (!username || !password || (role !== 'user' && role !== 'agent')) {
    return res.status(400).json({
      success: false,
      message: 'Username, password, and role are required.',
    });
  }

  try {
    const users = await readAuthUsers();
    const user = users.find((candidate) =>
      candidate.username.toLowerCase() === username.toLowerCase()
      && candidate.role === role
    );

    if (!user || !(await bcrypt.compare(password, user.passwordHash))) {
      return res.status(401).json({
        success: false,
        message: 'Invalid credentials for selected login type.',
      });
    }

    const token = randomUUID();
    sessionStore.set(token, {
      mobile: user.mobile,
      username: user.username,
      role: user.role,
      issuedAt: Date.now(),
    });
    setAuthCookie(res, token);

    return res.json({
      success: true,
      token,
      username: user.username,
      message: `Login successful (${user.role}). Welcome ${user.username}!`,
    });
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Unable to login right now. Please try again later.',
    });
  }
});

app.post('/api/auth/signup-user', async (req, res) => {
  if (enforceRateLimit(req, res, 'auth-signup-user', 60_000, 6)) {
    return;
  }

  const username = String(req.body?.username ?? '').trim();
  const password = String(req.body?.password ?? '');
  const mobile = String(req.body?.mobile ?? '').trim();

  if (username.length < 3 || password.length < 6 || !/^\d{10}$/.test(mobile)) {
    return res.status(400).json({
      success: false,
      message: 'Provide valid username, password, and 10-digit mobile number.',
    });
  }

  try {
    const users = await readAuthUsers();
    const usernameExists = users.some(
      (candidate) => candidate.username.toLowerCase() === username.toLowerCase(),
    );
    if (usernameExists) {
      return res.status(409).json({
        success: false,
        message: 'Username already exists. Please choose another.',
      });
    }

    const mobileExists = users.some((candidate) => candidate.mobile === mobile);
    if (mobileExists) {
      return res.status(409).json({
        success: false,
        message: 'Mobile already registered. Please login instead.',
      });
    }

    const nextUser: AuthUser = {
      username,
      passwordHash: await bcrypt.hash(password, PASSWORD_SALT_ROUNDS),
      mobile,
      role: 'user',
    };

    const updated = [...users, nextUser];
    await writeAuthUsers(updated);

    return res.status(201).json({
      success: true,
      message: 'Signup successful. You can now login as User.',
    });
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Unable to complete signup right now. Please try again later.',
    });
  }
});

app.post('/api/auth/bootstrap-admin', async (req, res) => {
  const configuredSecret = String(process.env['BOOTSTRAP_ADMIN_SECRET'] ?? '').trim();
  if (!configuredSecret) {
    return res.status(503).json({
      success: false,
      message: 'Bootstrap is not configured on this server.',
    });
  }

  const providedSecret = String(req.body?.secret ?? '').trim();
  if (!providedSecret || providedSecret !== configuredSecret) {
    return res.status(403).json({
      success: false,
      message: 'Invalid bootstrap secret.',
    });
  }

  const username = String(req.body?.username ?? '').trim();
  const password = String(req.body?.password ?? '');
  const mobile = String(req.body?.mobile ?? '').trim();

  if (username.length < 3 || password.length < 8 || !/^\d{10}$/.test(mobile)) {
    return res.status(400).json({
      success: false,
      message: 'Provide valid admin username, strong password, and 10-digit mobile number.',
    });
  }

  try {
    const users = await readAuthUsers();
    const hasAnyAgent = users.some((candidate) => candidate.role === 'agent');
    if (hasAnyAgent) {
      return res.status(409).json({
        success: false,
        message: 'Admin bootstrap already completed.',
      });
    }

    const usernameExists = users.some((candidate) => candidate.username.toLowerCase() === username.toLowerCase());
    const mobileExists = users.some((candidate) => candidate.mobile === mobile);
    if (usernameExists || mobileExists) {
      return res.status(409).json({
        success: false,
        message: 'Username or mobile already exists.',
      });
    }

    const adminUser: AuthUser = {
      username,
      passwordHash: await bcrypt.hash(password, PASSWORD_SALT_ROUNDS),
      mobile,
      role: 'agent',
    };

    await writeAuthUsers([...users, adminUser]);

    return res.status(201).json({
      success: true,
      message: 'Admin bootstrap completed.',
    });
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Unable to bootstrap admin right now.',
    });
  }
});

app.post('/api/auth/logout', (req, res) => {
  const token = getSessionTokenFromRequest(req);
  if (token) {
    sessionStore.delete(token);
  }
  clearAuthCookie(res);

  return res.json({
    success: true,
    message: 'Logged out successfully.',
  });
});

app.get('/api/auth/me', async (req, res) => {
  const session = resolveSessionFromRequest(req);
  if (!session) {
    return res.status(401).json({
      success: false,
      message: 'Unauthorized',
    });
  }

  const role = await resolveSessionRole(session);

  return res.json({
    success: true,
    mobile: session.mobile,
    username: session.username,
    role,
  });
});

app.get('/api/bookings', async (req, res) => {
  const session = resolveSessionFromRequest(req);
  if (!session) {
    return res.status(401).json({
      success: false,
      message: 'Unauthorized',
    });
  }

  try {
    const allBookings = await readBookingEntries();
    const userBookings = allBookings
      .filter((entry) => entry.mobile === session.mobile)
      .sort((a, b) => b.createdAt.localeCompare(a.createdAt));

    return res.json(userBookings);
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to load booking history.',
    });
  }
});

app.post('/api/bookings', async (req, res) => {
  const session = resolveSessionFromRequest(req);
  if (!session) {
    return res.status(401).json({
      success: false,
      message: 'Unauthorized',
    });
  }

  const type = String(req.body?.type ?? '').trim();
  if (type !== 'hotel' && type !== 'cab') {
    return res.status(400).json({
      success: false,
      message: 'Invalid booking type.',
    });
  }

  try {
    const allBookings = await readBookingEntries();
    const nextBooking: BookingEntry = {
      id: randomUUID(),
      mobile: session.mobile,
      type,
      createdAt: new Date().toISOString(),
    };

    const updated = [nextBooking, ...allBookings].slice(0, 500);
    await writeBookingEntries(updated);

    const userBookings = updated.filter((entry) => entry.mobile === session.mobile);
    return res.status(201).json(userBookings);
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to save booking history.',
    });
  }
});

app.get('/api/agent-register', async (_req, res) => {
  try {
    const entries = await readAgentRegisterEntries();
    return res.json(entries.slice(0, 100));
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to load travel agent register.',
    });
  }
});

app.post('/api/agent-register', async (req, res) => {
  if (enforceRateLimit(req, res, 'agent-register-post', 60_000, 12)) {
    return;
  }

  const agencyName = String(req.body?.agencyName ?? '').trim();
  const agentName = String(req.body?.agentName ?? '').trim();
  const mobile = String(req.body?.mobile ?? '').trim();
  const email = String(req.body?.email ?? '').trim().toLowerCase();
  const city = String(req.body?.city ?? '').trim();
  const note = String(req.body?.note ?? '').trim();
  const requestedServices: string[] = Array.isArray(req.body?.services)
    ? req.body.services
      .map((item: unknown) => (typeof item === 'string' ? item : String(item)).trim())
      .filter((item: string) => item.length > 0)
    : [];

  if (agencyName.length < 2 || agentName.length < 2 || !/^\d{10}$/.test(mobile) || !/^\S+@\S+\.\S+$/.test(email) || city.length < 2) {
    return res.status(400).json({
      success: false,
      message: 'Please provide valid agency, agent name, mobile, email, and city.',
    });
  }

  try {
    const existing = await readAgentRegisterEntries();
    const dedupedServices: string[] = Array.from(new Set<string>(requestedServices)).slice(0, 10);

    const nextEntry: AgentRegisterEntry = {
      id: randomUUID(),
      agencyName,
      agentName,
      mobile,
      email,
      city,
      services: dedupedServices,
      note: note.slice(0, 500),
      createdAt: new Date().toISOString(),
    };

    const updated = [nextEntry, ...existing].slice(0, 1000);
    await writeAgentRegisterEntries(updated);

    return res.status(201).json({
      success: true,
      message: 'Agent registration saved successfully.',
      entry: nextEntry,
    });
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Unable to save agent registration right now.',
    });
  }
});

app.get('/api/admin/backup/export', async (req, res) => {
  if (!(await isAdminRequest(req))) {
    return res.status(403).json({
      success: false,
      message: 'Admin access required.',
    });
  }

  try {
    const payload: BackupPayload = {
      authUsers: await readAuthUsers(),
      feedbackEntries: await readFeedbackEntries(),
      bookingEntries: await readBookingEntries(),
      agentRegisterEntries: await readAgentRegisterEntries(),
    };

    return res.json({
      success: true,
      exportedAt: new Date().toISOString(),
      payload,
    });
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to export backup data.',
    });
  }
});

app.post('/api/admin/backup/import', async (req, res) => {
  if (!(await isAdminRequest(req))) {
    return res.status(403).json({
      success: false,
      message: 'Admin access required.',
    });
  }

  const payload = req.body?.payload as Partial<BackupPayload> | undefined;
  if (!payload || typeof payload !== 'object') {
    return res.status(400).json({
      success: false,
      message: 'Backup payload is required.',
    });
  }

  const authUsers = Array.isArray(payload.authUsers) ? payload.authUsers : [];
  const feedbackEntries = Array.isArray(payload.feedbackEntries) ? payload.feedbackEntries : [];
  const bookingEntries = Array.isArray(payload.bookingEntries) ? payload.bookingEntries : [];
  const agentRegisterEntries = Array.isArray(payload.agentRegisterEntries) ? payload.agentRegisterEntries : [];

  if (authUsers.length === 0 && feedbackEntries.length === 0 && bookingEntries.length === 0 && agentRegisterEntries.length === 0) {
    return res.status(400).json({
      success: false,
      message: 'Payload does not contain backup arrays.',
    });
  }

  try {
    await writeAuthUsers(authUsers);
    await writeFeedbackEntries(feedbackEntries);
    await writeBookingEntries(bookingEntries);
    await writeAgentRegisterEntries(agentRegisterEntries);

    return res.status(201).json({
      success: true,
      message: 'Backup data imported successfully.',
      counts: {
        authUsers: authUsers.length,
        feedbackEntries: feedbackEntries.length,
        bookingEntries: bookingEntries.length,
        agentRegisterEntries: agentRegisterEntries.length,
      },
    });
  } catch {
    return res.status(500).json({
      success: false,
      message: 'Failed to import backup data.',
    });
  }
});

/**
 * Example Express Rest API endpoints can be defined here.
 * Uncomment and define endpoints as necessary.
 *
 * Example:
 * ```ts
 * app.get('/api/{*splat}', (req, res) => {
 *   // Handle API request
 * });
 * ```
 */

/**
 * Serve static files from /browser
 */
app.use(
  express.static(browserDistFolder, {
    maxAge: '1y',
    index: false,
    redirect: false,
  }),
);

/**
 * Handle all other requests by rendering the Angular application.
 */
app.use((req, res, next) => {
  angularApp
    .handle(req)
    .then((response) =>
      response ? writeResponseToNodeResponse(response, res) : next(),
    )
    .catch(next);
});

/**
 * Start the server if this module is the main entry point, or it is ran via PM2.
 * The server listens on the port defined by the `PORT` environment variable, or defaults to 4000.
 */
if (isMainModule(import.meta.url) || process.env['pm_id']) {
  const port = process.env['PORT'] || 4000;
  app.listen(port, (error) => {
    if (error) {
      throw error;
    }

    console.log(`Node Express server listening on http://localhost:${port}`);
  });
}

/**
 * Request handler used by the Angular CLI (for dev-server and during build) or Firebase Cloud Functions.
 */
export const reqHandler = createNodeRequestHandler(app);
