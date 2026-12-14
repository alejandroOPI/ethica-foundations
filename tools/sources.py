"""Rebuild the bilingual proposition index from the pinned public-domain texts."""

import json
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REVISION = "6d4c0461265e50a3bbedb640fe60d9ad292b50a7"
BASE = f"https://raw.githubusercontent.com/Nakammura/spinoza-ethica-lean/{REVISION}/texts"
COUNTS = (36, 49)
ROMAN = ("", "I", "II", "III", "IV", "V")
LATIN = re.compile(
    r"\bPROPOSITIO\s+([IVXLCD]+)\s*[:.](.*?)DEMONSTRATIO\s*:?(.*?)"
    r"(?=Q\.?\s*E\.?\s*D\.?|PROPOSITIO\s+[IVXLCD]+\s*[:.]|SCHOLIUM|COROLLARIUM|$)",
    re.S,
)
ENGLISH = re.compile(r'<div id="prop (\d+)"[^>]*>.*?}}(.*?)</div>')
REFERENCE = re.compile(
    r"\bpropositio(?:nem|nes|nis|num|ne|)\s+"
    r"(\d+(?:(?:, | et | vel )\d+)*)(?: partis ([IV]+)| hujus)?\b",
    re.I,
)
SHARED_PART = {
    (3, 12, 17): 2, (3, 28, 7): 2, (4, 59, 3): 3,
    (5, 4, 12): 2, (5, 10, 40): 2, (5, 35, 11): 1, (5, 41, 22): 4,
}


def fetch(filename):
    return subprocess.check_output(["curl", "-fsSL", "--retry", "3", f"{BASE}/{filename}"]).decode()


def roman(number):
    result = ""
    for value, numeral in [(50, "L"), (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")]:
        count, number = divmod(number, value)
        result += numeral * count
    return result


def references(part, number, proof):
    targets = set()
    for match in REFERENCE.finditer(proof):
        for raw in re.findall(r"\d+", match[1]):
            target = int(raw)
            book = ROMAN.index(match[2]) if match[2] else part
            if not match[0].endswith(" hujus") and not match[2]:
                book = SHARED_PART.get((part, number, target), book)
            targets.add((book, target))
    for target in re.findall(r"\b(\d+) propositionem\b", proof):
        targets.add((part, int(target)))
    if re.search(r"\b(?:præcedent\w*|præcedens|antecedentem propositionem)\b", proof, re.I):
        targets.add((part, number - 1))
    for book, target in targets:
        if not 1 <= target <= COUNTS[book - 1] or (book, target) >= (part, number):
            raise ValueError(f"Review {part}.{number} → {book}.{target}: {proof}")
    return [f"{book}.{target}" for book, target in sorted(targets)]


def compact(text):
    return " ".join(text.split())


def read_part(part):
    latin = LATIN.findall(fetch(f"ethica{part}_la.txt"))
    english = ENGLISH.findall(fetch(f"en_part{part}_elwes.txt"))
    if len(latin) != COUNTS[part - 1] or len(english) != len(latin):
        raise ValueError(f"Incomplete part {part}")
    rows = []
    for number, ((label, statement, proof), (anchor, translation)) in enumerate(zip(latin, english), 1):
        if label != roman(number) or str(number) != anchor:
            raise ValueError(f"Misaligned text at {part}.{number}: {label}, {anchor}")
        translation = re.sub(r"<ref [^>]+/>", "", translation.replace("''", ""))
        translation = re.sub(r"\[\[[^|]+\|([^]]+)]]", r"\1", translation)
        proof = compact(proof)
        rows.append(dict(id=f"{part}.{number}", latin=compact(statement),
                         english=compact(translation), proof=proof,
                         cites=references(part, number, proof)))
    return rows


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=5) as pool:
        rows = [row for part in pool.map(read_part, range(1, 3)) for row in part]
    target = ROOT / "edition" / "texts.json"
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(f"{len(rows)} bilingual statements, {sum(len(row['cites']) for row in rows)} references")
