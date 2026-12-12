"""Inspect the brando/veribench dataset schema and save the first 10 EasySet tasks."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path
from typing import Any

from datasets import get_dataset_config_names, load_dataset

DATASET_ID = "brando/veribench"
OUTPUT_PATH = Path(__file__).resolve().parent.parent / "data" / "easyset_10.json"


def to_json_compatible(value: Any) -> Any:
    """Recursively convert dataset values into JSON-serializable types."""
    if isinstance(value, (str, int, float, bool)) or value is None:
        return value
    if isinstance(value, dict):
        return {str(k): to_json_compatible(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [to_json_compatible(v) for v in value]
    return str(value)


def main() -> None:
    configs = get_dataset_config_names(DATASET_ID)
    print(f"Dataset configs: {configs}")

    config_name = configs[0] if configs else None
    dataset = load_dataset(DATASET_ID, config_name) if config_name else load_dataset(DATASET_ID)

    print(f"Splits: {list(dataset.keys())}")
    for split_name, split_ds in dataset.items():
        print(f"Split '{split_name}': {len(split_ds)} rows, columns={split_ds.column_names}")

    split_name = "test" if "test" in dataset else next(iter(dataset.keys()))
    rows = dataset[split_name]

    print(f"Column 'subset' value counts: {dict(Counter(rows['subset']))}")
    print(f"Column 'domain' value counts: {dict(Counter(rows['domain']))}")

    easyset_rows = [
        to_json_compatible(dict(row))
        for row in rows
        if row.get("domain") == "easy_set"
    ]
    easyset_rows.sort(key=lambda r: (r.get("ast_nodes", 0), r.get("task_id", "")))
    print(f"Filtered {len(easyset_rows)} tasks with domain == 'easy_set'.")

    selected = easyset_rows[:10]
    OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    with OUTPUT_PATH.open("w", encoding="utf-8") as f:
        json.dump(selected, f, indent=2, ensure_ascii=False)

    print(f"Saved {len(selected)} smallest easy_set tasks to {OUTPUT_PATH}")
    for idx, item in enumerate(selected, start=1):
        name = item.get("task_id", f"row_{idx}")
        ast_nodes = item.get("ast_nodes")
        print(f"  {idx}. {name} (ast_nodes={ast_nodes})")


if __name__ == "__main__":
    main()
