"""Specialize the provider's offline verifier to the two comparison modules."""
from pathlib import Path
import re
import sys
source = (Path(sys.argv[1]) / "MinimaInternalReplay.lean").read_text()
clients = ["FirstJump.StatementAudit", "FirstJump.OrdinaryStatementAudit"]
roots = []
for client in clients:
    text = Path(client.replace(".", "/") + ".lean").read_text()
    roots += ["`" + client + "." + name for name in re.findall(r"^theorem (\w+)", text, re.M)]
assert len(roots) == 21
source = source.replace("MinimaInternalReplay", "StatementAuditReplay")
source = source.replace("(`FirstJump.Minima.Internal).isPrefixOf m || m == `MinimaInternalCheck",
                        " || ".join("m == `" + c for c in clients))
source = source.replace("#[{module := `MinimaInternalCheck}]",
                        "#[" + ", ".join("{module := `" + c + "}" for c in clients) + "]")
source = (source[:source.index("def roots :=")] +
          "def roots := [\n  " + ",\n  ".join(roots) + "]\n\n" +
          source[source.index("def run (env"):])
assert "Minima" not in source
Path("check/AuditReplay.lean").write_text(source)
