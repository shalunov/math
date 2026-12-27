import IU881KernelDifference
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}

def eventPartial (F : M.obj) (n : N M) (z : Real M) :=
  SumTo M (Values M (eventLaw d z) F) n

theorem eventValuesV (F : M.obj) (v : RV A y) :
    V A (fun t => Values M (eventLaw d (y t)) F) :=
  codedGraphV (p:=fun t i => read M (eventLaw d (y t)) (read M F i)) M.omega
    ((eventLawV d v.up).rd ((V.const F).rd (V.last _)))
    (fun _ => (V.const _).rd ((V.const F).rd (V.root M)))

theorem eventPartialV (F : M.obj) (u : Num A i) (v : RV A y) :
    V A (fun t => eventPartial d F (i t) (y t)) :=
  vSumTo (eventValuesV d F v) u

theorem partial_codesD (F : M.obj) (u : Num A i) :
    D A (fun t => allRailCodes M (eventPartial d F (i t))) := by
  apply D.allN
  have j := Num.norm (V.last A)
  exact (vcut (V.const (IU882.C M)) ((qReadV j.v).up.mem
    (eventPartialV d F u.up.up (RV.view (V.last _))))).mem (V.const _)

theorem readable_roster (ad : AD M) (s : historySets d)
    (u : Maps M M.omega (readableEvents d) F) : Maps M M.omega (ActualBorel M) F :=
  ⟨u.1,fun i h => ((readable_spec d ad s _).mp (u.2 i h)).1⟩

theorem event_values (ad : AD M) (s : historySets d) (u : Maps M M.omega (readableEvents d) F)
    (z : Real M) : Maps M M.omega (NumberCuts M) (Values M (eventLaw d z) F) :=
  law_values (event_probability d ad s z).1 (readable_roster d ad s u)

theorem partial_cut (ad : AD M) (s : historySets d) (u : Maps M M.omega (readableEvents d) F)
    (n : N M) (z : Real M) : M.mem (eventPartial d F n z) (NumberCuts M) :=
  sumTo_mem (event_values d ad s u z) n

theorem partial_step (ad : AD M) (s : historySets d) (u : Maps M M.omega (readableEvents d) F)
    (n : N M) : eventPartial d F (S n) =
      fun z => CutAdd M (eventPartial d F n z) (eventValue d (read M F n.v) z) := by
  funext z
  rw [eventPartial,sumTo_succ (event_values d ad s u z),values_read]
  rfl

theorem partial_rails (ad : AD M) (s : historySets d) (u : Maps M M.omega (readableEvents d) F)
    (n : N M) : CutRails M (eventPartial d F n) := by
  have v (n) : allRailCodes M (eventPartial d F n) → CutRails M (eventPartial d F n) :=
    rails_from_codes (fun z => eventPartialV d F (Num.const n) z) (partial_cut d ad s u n)
  apply v n
  apply D.ind (r:=fun k => allRailCodes M (eventPartial d F k))
    (partial_codesD d F (Num.norm (V.root M))) _ _ n
  · rw [show eventPartial d F 0 = fun _ => M.empty from
      funext fun z => sumTo_zero (event_values d ad s u z)]
    exact rail_codes (fixedRails (numerical_zero _))
  intro k ih
  rw [partial_step d ad s u]
  exact rail_codes ((v k ih).add (((readable_spec d ad s _).mp (u.2 _ k.ok)).2))

theorem partial_increasing (ad : AD M) (s : historySets d)
    (u : Maps M M.omega (readableEvents d) F) (z : Real M) :
    Increasing M (SumBank M (Values M (eventLaw d z) F)) := by
  have g := event_values d ad s u z
  intro i j h
  rw [sumBank_read,sumBank_read]
  revert h
  apply D.ind (r:=fun k => i ≤ k →
    M.sub (SumTo M (Values M (eventLaw d z) F) i) (SumTo M (Values M (eventLaw d z) F) k)) _ _ _ j
  · have k := Num.norm (V.root M)
    exact ((Num.const i).le k).imp (dsub (V.const _) (vSumTo (V.const _) k))
  · rintro (rfl|v)
    · exact subId _
    exact (lt0 i v).elim
  intro k ih t
  rcases t with rfl|v
  · exact subId _
  rw [sumTo_succ g]
  exact subChain (ih (ltS.mp v)) (cut_add_increasing (sumTo_mem g _) (g.2 _ k.ok))

end IU881.Freeze
