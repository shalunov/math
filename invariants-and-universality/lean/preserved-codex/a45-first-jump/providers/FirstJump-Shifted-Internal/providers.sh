#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
cd "$RROOT"
mkdir -p build/RR logs/final
python3 - <<'PY' >logs/InternalShifted.mk
from pathlib import Path
import re
print('include StrictStock.mk')
for f in list(Path('RR').glob('Model*.lean'))+[Path(n+'.lean') for n in ['LawProgramBridge','BumpNames','GridBridge']]:
    print('build/'+str(f.with_suffix('.olean'))+': '+str(f)+' '+' '.join('build/'+name.replace('.','/')+'.olean' for name in re.findall(r'^import ([\w.]+)',f.read_text(),re.M)))
    print('\t@echo '+str(f)+'; lean -j2 -DwarningAsError=true -o $@ $< >logs/final/'+f.stem+'.log 2>&1 || { cat logs/final/'+f.stem+'.log; exit 1; }')
PY
make -j3 -f logs/InternalShifted.mk build/RR/ModelCone.olean build/RR/ModelDegreeGraph.olean build/RR/ModelSlice.olean build/RR/ModelJointRecovery.olean build/RR/ModelFixedPrograms.olean build/RR/ModelReadRecord.olean build/RR/ModelRoundDigits.olean build/RR/ModelCubeRank.olean build/RR/ModelInner.olean build/RR/ModelSparseMass.olean build/RR/ModelTickets.olean build/RR/ModelPairSplit.olean build/YuDCChoices.olean build/J821Thin.olean build/RR/ModelCover.olean build/RR/ModelJointLaw.olean build/RR/ModelStatement.olean build/YuDCNative.olean build/RR/ModelCubeAgreement.olean build/RR/ModelChartReader.olean build/RR/ModelCubePayoff.olean build/IU823Interpret.olean build/J821FirstFit.olean build/RR/ModelBallEnergy.olean build/RR/ModelIncrement.olean build/RR/ModelPolarization.olean build/RR/ModelPrefixMass.olean build/RR/ModelSigma.olean build/YuCuts.olean build/YuTail.olean build/J821Approx.olean build/J821Budget.olean
