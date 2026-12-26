"""Run the Nanoda checker bundled with Lean 4.35.0 on the named export."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

config = {
    'use_stdin': False,
    'export_file_path': str(Path(sys.argv[1]).resolve()),
    'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'unpermitted_axiom_hard_error': True,
    'num_threads': 2,
    'nat_extension': True,
    'string_extension': True,
}
with tempfile.TemporaryDirectory(dir=Path(sys.argv[1]).resolve().parent) as tmp:
    p = Path(tmp) / 'config.json'
    p.write_text(json.dumps(config), encoding='utf8')
    subprocess.run(['nanoda_bin', str(p)], check=True)
