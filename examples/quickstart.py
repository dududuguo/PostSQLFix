"""Run a local binding repair with a preserved filter."""

import sqlite3
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory

from postsqlfix import repair_sqlite


def main():
    with TemporaryDirectory() as folder:
        database = Path(folder) / "invoices.sqlite"
        with closing(sqlite3.connect(database)) as db:
            db.executescript("""
                CREATE TABLE invoices(id INTEGER PRIMARY KEY, totalAmount INTEGER, customer_id INT);
                INSERT INTO invoices VALUES (1, 42, 7), (2, 90, 8);
            """)
        candidate = "SELECT i.total_amount FROM invoices AS i WHERE id=1"
        result = repair_sqlite(candidate, database)
        print(result)
        assert result.status == "repaired" and result.model_requests == 0
        with closing(sqlite3.connect(database.as_uri() + "?mode=ro", uri=True)) as db:
            assert db.execute(result.sql).fetchall() == [(42,)]


if __name__ == "__main__":
    main()
