import IUGregoryActualElementarityRegisterFormation
import IUGregoryActualUpperRegisterBind
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment.DeltaFormula

/-- All variable fields of the complete native elementarity
matrix are actual lookups in one bounded packet. -/
def actualElementarityCertificateF {n : ℕ}
    (om zero one two three four five width out certificate : Fin n) : DeltaFormula n :=
  bindActualPair certificate (fun up graph values=>
    bindRawRegisterF 9 (up (om)) (graph) (values) (fun p9 v9=>
    bindRawRegisterF 10 (p9 (up (om))) (p9 (graph)) (p9 (values)) (fun p10 v10=>
    bindRawRegisterF 11 (p10 (p9 (up (om)))) (p10 (p9 (graph))) (p10 (p9 (values))) (fun p11 v11=>
    bindRawRegisterF 12 (p11 (p10 (p9 (up (om))))) (p11 (p10 (p9 (graph)))) (p11 (p10 (p9 (values)))) (fun p12 v12=>
    bindRawRegisterF 13 (p12 (p11 (p10 (p9 (up (om)))))) (p12 (p11 (p10 (p9 (graph))))) (p12 (p11 (p10 (p9 (values))))) (fun p13 v13=>
    bindRawRegisterF 14 (p13 (p12 (p11 (p10 (p9 (up (om))))))) (p13 (p12 (p11 (p10 (p9 (graph)))))) (p13 (p12 (p11 (p10 (p9 (values)))))) (fun p14 v14=>
    bindRawRegisterF 15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))) (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))) (p14 (p13 (p12 (p11 (p10 (p9 (values))))))) (fun p15 v15=>
    bindRawRegisterF 16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))) (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))) (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))) (fun p16 v16=>
    bindRawRegisterF 17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))) (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))) (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))) (fun p17 v17=>
    bindRawRegisterF 18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))) (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))) (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))) (fun p18 v18=>
    bindRawRegisterF 19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))) (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))) (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))) (fun p19 v19=>
    bindRawRegisterF 20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))) (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))) (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))) (fun p20 v20=>
    bindRawRegisterF 21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))) (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))) (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))) (fun p21 v21=>
    bindRawRegisterF 22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))))) (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))))) (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))))) (fun p22 v22=>
    bindRawRegisterF 23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))) (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))))) (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))))) (fun p23 v23=>
    bindRawRegisterF 24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))))))) (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))))))) (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))))))) (fun p24 v24=>
    bindRawRegisterF 25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))))) (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))))))) (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))))))) (fun p25 v25=>
    bindRawRegisterF 26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))))))))) (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))))))))) (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))))))))) (fun p26 v26=>
    bindRawRegisterF 27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))))))) (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))))))))) (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))))))))) (fun p27 v27=>
    bindRawRegisterF 28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))))))))))) (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))))))))))) (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))))))))))) (fun p28 v28=>
    bindRawRegisterF 29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))))))))) (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))))))))))) (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))))))))))) (fun p29 v29=>
    bindRawRegisterF 30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))))))))))))) (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))))))))))))) (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))))))))))))) (fun p30 v30=>
    bindRawRegisterF 31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))))))))))) (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))))))))))))) (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))))))))))))) (fun p31 v31=>
    bindRawRegisterF 32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))))))))))))))) (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))))))))))))))) (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))))))))))))))) (fun p32 v32=>
    bindRawRegisterF 33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))))))))))))) (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))))))))))))))) (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))))))))))))))) (fun p33 v33=>
    bindRawRegisterF 34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om))))))))))))))))))))))))))) (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph)))))))))))))))))))))))))) (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values)))))))))))))))))))))))))) (fun p34 v34=>
    bindRawRegisterF 35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))))))))))))))) (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (graph))))))))))))))))))))))))))) (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (values))))))))))))))))))))))))))) (fun p35 v35=>
      actualElementarityRegisterF.relabelSlots
        ![p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (om)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (zero)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (one)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (two)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (three)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (four)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (five)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (width)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (p9 (up (out)))))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (p10 (v9)))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (p11 (v10))))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (p12 (v11)))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (p13 (v12))))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (p14 (v13)))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (p15 (v14))))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (p16 (v15)))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (p17 (v16))))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (p18 (v17)))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (p19 (v18))))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (p20 (v19)))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (p21 (v20))))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (p22 (v21)))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (p23 (v22))))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (p24 (v23)))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (p25 (v24))))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (p26 (v25)))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (p27 (v26))))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (p28 (v27)))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (p29 (v28))))))),
          p35 (p34 (p33 (p32 (p31 (p30 (v29)))))),
          p35 (p34 (p33 (p32 (p31 (v30))))),
          p35 (p34 (p33 (p32 (v31)))),
          p35 (p34 (p33 (v32))),
          p35 (p34 (v33)),
          p35 (v34),
          v35]))))))))))))))))))))))))))))

private theorem readRegisterCons {k j : ℕ} (f : Fin k→ℕ) (a : Fin k) (v : Fin j→Fin k) :
    f ∘ Matrix.vecCons a v = Matrix.vecCons (f a) (f ∘ v) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [Function.comp_apply,Matrix.cons_val_succ]

set_option maxHeartbeats 1400000 in
theorem realize_actualElementarityCertificateF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    {n : ℕ} (om zero one two three four five width out certificate : Fin n) (t : Fin n→ℕ)
    (hOm : t om=omega) :
    (actualElementarityCertificateF om zero one two three four five width out certificate).realize (rawMem E) t ↔
      ∃ (graph values : ℕ) (r : Fin 27→ℕ),ModelsSetPair (rawMem E) (t certificate) graph values ∧
        (∀ i,rawMem E (r i) values ∧ RawRunValue (rawMem E) graph (nums (i.val+9)) (r i)) ∧
        actualElementarityRegisterF.realize (rawMem E)
          (Fin.append (![t om,t zero,t one,t two,t three,t four,t five,t width,t out] : Fin 9→ℕ) r) := by
  let R := rawMem E
  let setup : Fin 9→ℕ := ![t om,t zero,t one,t two,t three,t four,t five,t width,t out]
  unfold actualElementarityCertificateF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun graph values=>
    ∃ r : Fin 27→ℕ,(∀ i,R (r i) values ∧ RawRunValue R graph (nums (i.val+9)) (r i)) ∧
      actualElementarityRegisterF.realize R (Fin.append setup r)) ?_).trans ?_
  · intro s graph r' values
    simp (config := {maxSteps := 500000}) (disch := simp only [Fin.snoc_castSucc,Function.comp_apply,hOm]) only [R,realize_bindRawRegisterF H ext,realize_relabelSlots,hOm,Fin.snoc_castSucc,Fin.snoc_last,
      Function.comp_apply]
    constructor
    · rintro ⟨v9,m9,r9,v10,m10,r10,v11,m11,r11,v12,m12,r12,v13,m13,r13,v14,m14,r14,v15,m15,r15,v16,m16,r16,v17,m17,r17,v18,m18,r18,v19,m19,r19,v20,m20,r20,v21,m21,r21,v22,m22,r22,v23,m23,r23,v24,m24,r24,v25,m25,r25,v26,m26,r26,v27,m27,r27,v28,m28,r28,v29,m29,r29,v30,m30,r30,v31,m31,r31,v32,m32,r32,v33,m33,r33,v34,m34,r34,v35,m35,r35,run⟩
      let r : Fin 27→ℕ := ![v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35]
      refine ⟨r,?_,?_⟩
      · intro i
        fin_cases i
        · exact ⟨m9,r9⟩
        · exact ⟨m10,r10⟩
        · exact ⟨m11,r11⟩
        · exact ⟨m12,r12⟩
        · exact ⟨m13,r13⟩
        · exact ⟨m14,r14⟩
        · exact ⟨m15,r15⟩
        · exact ⟨m16,r16⟩
        · exact ⟨m17,r17⟩
        · exact ⟨m18,r18⟩
        · exact ⟨m19,r19⟩
        · exact ⟨m20,r20⟩
        · exact ⟨m21,r21⟩
        · exact ⟨m22,r22⟩
        · exact ⟨m23,r23⟩
        · exact ⟨m24,r24⟩
        · exact ⟨m25,r25⟩
        · exact ⟨m26,r26⟩
        · exact ⟨m27,r27⟩
        · exact ⟨m28,r28⟩
        · exact ⟨m29,r29⟩
        · exact ⟨m30,r30⟩
        · exact ⟨m31,r31⟩
        · exact ⟨m32,r32⟩
        · exact ⟨m33,r33⟩
        · exact ⟨m34,r34⟩
        · exact ⟨m35,r35⟩
      · convert run using 1
        simp only [readRegisterCons,Fin.snoc_castSucc,Fin.snoc_last]
        funext i
        fin_cases i <;> rfl
    · rintro ⟨r,h,run⟩
      refine ⟨r 0,(h 0).1,(h 0).2,
        r 1,(h 1).1,(h 1).2,
        r 2,(h 2).1,(h 2).2,
        r 3,(h 3).1,(h 3).2,
        r 4,(h 4).1,(h 4).2,
        r 5,(h 5).1,(h 5).2,
        r 6,(h 6).1,(h 6).2,
        r 7,(h 7).1,(h 7).2,
        r 8,(h 8).1,(h 8).2,
        r 9,(h 9).1,(h 9).2,
        r 10,(h 10).1,(h 10).2,
        r 11,(h 11).1,(h 11).2,
        r 12,(h 12).1,(h 12).2,
        r 13,(h 13).1,(h 13).2,
        r 14,(h 14).1,(h 14).2,
        r 15,(h 15).1,(h 15).2,
        r 16,(h 16).1,(h 16).2,
        r 17,(h 17).1,(h 17).2,
        r 18,(h 18).1,(h 18).2,
        r 19,(h 19).1,(h 19).2,
        r 20,(h 20).1,(h 20).2,
        r 21,(h 21).1,(h 21).2,
        r 22,(h 22).1,(h 22).2,
        r 23,(h 23).1,(h 23).2,
        r 24,(h 24).1,(h 24).2,
        r 25,(h 25).1,(h 25).2,
        r 26,(h 26).1,(h 26).2,?_⟩
      convert run using 1
      simp only [readRegisterCons,Fin.snoc_castSucc,Fin.snoc_last]
      funext i
      fin_cases i <;> rfl
  · constructor
    · rintro ⟨g,s,hP,r,fields,run⟩
      exact ⟨g,s,r,hP,fields,run⟩
    · rintro ⟨g,s,r,hP,fields,run⟩
      exact ⟨g,s,hP,r,fields,run⟩

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_actualElementarityCertificateF
