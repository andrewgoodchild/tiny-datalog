-- The database of lesson 28: tables some other application owns.
-- Nothing here knows about Datalog.

CREATE TABLE dependencies (
  package  TEXT NOT NULL,
  needs    TEXT,                -- NULL: nobody has looked yet
  added_by TEXT
);
INSERT INTO dependencies VALUES
  ('shop',     'web',      'ana'),
  ('shop',     'payments', 'ana'),
  ('web',      'http',     'raj'),
  ('http',     'tls',      'raj'),
  ('payments', 'tls',      'ana'),
  ('payments', 'json',     'ana'),
  ('payments', 'json',     'raj'),
  ('tls',      'bignum',   'raj'),
  ('reports',  'json',     'mei'),
  ('reports',  'csv',      'mei'),
  ('csv',      NULL,       'mei');

CREATE TABLE services (
  name    TEXT PRIMARY KEY,
  package TEXT NOT NULL,
  owner   TEXT
);
INSERT INTO services VALUES
  ('storefront', 'shop',    'ana'),
  ('dashboard',  'reports', 'mei'),
  ('status',     'static',  NULL);

CREATE TABLE advisories (
  id       TEXT PRIMARY KEY,
  package  TEXT NOT NULL,
  severity INTEGER NOT NULL
);
INSERT INTO advisories VALUES
  ('adv_7', 'bignum', 9),
  ('adv_9', 'csv',    5);
