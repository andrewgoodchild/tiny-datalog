-- The database of lesson 29: 1,000 customers with 3 shops each, 50 shops
-- with 200 of 5,000 products each, and one recall.

CREATE TABLE visits (customer INTEGER, shop INTEGER);
CREATE TABLE stock (shop INTEGER, product INTEGER);
CREATE TABLE recalls (product INTEGER, reason TEXT);

WITH RECURSIVE n(i) AS (SELECT 0 UNION ALL SELECT i + 1 FROM n WHERE i < 2999)
INSERT INTO visits SELECT i / 3, (i * 7 + i / 3) % 50 FROM n;

WITH RECURSIVE n(i) AS (SELECT 0 UNION ALL SELECT i + 1 FROM n WHERE i < 9999)
INSERT INTO stock SELECT i / 200, (i * 37) % 5000 FROM n;

INSERT INTO recalls VALUES (1234, 'may contain nuts');
