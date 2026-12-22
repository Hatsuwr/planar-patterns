from pathlib import Path
import sys, subprocess
if not __debug__:
    raise RuntimeError("Run without optimization.")
dir=Path(__file__).resolve().parent

for f in ['example.py']:
    print(f,flush=True)
    subprocess.run([sys.executable,"-I","-B","-S",str(dir/f)],check=True)
