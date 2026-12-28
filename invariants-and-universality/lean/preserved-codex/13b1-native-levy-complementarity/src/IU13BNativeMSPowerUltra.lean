import IU13BNativeMSPowerFilter

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def PowerDecision (M : ZFCModel.{0}) (X ν : M.obj) :=
  ∀ D, M.sub D X → M.mem D ν ∨ ∃ E, M.mem E ν ∧ ∀ a, M.mem a E → ¬M.mem a D

theorem finite_successor_decision {k U n μ X Y ν : M.obj} (hU : Ultra M k U)
    (dec : PowerDecision M X μ) (hX : ∀ t, M.mem t X ↔ M.Map t n k) (scope : PowerScope M n k μ)
    (hY : ∀ t, M.mem t Y ↔ M.Map t (M.succ n) k)
    (hν : FiniteSuccSpec M n U μ Y ν) : PowerDecision M Y ν := by
  intro D sd
  obtain ⟨E,e⟩ := M.cut Y (M.env D) (fun q => ¬M.mem (q 0) (q 1)) (by sets16410)
  change ∀ t, M.mem t E ↔ M.mem t Y ∧ ¬M.mem t D at e
  obtain ⟨P,p⟩ := M.cut X (push U (push D (M.env n)))
    (fun q => ∃ B, M.mem B (q 1) ∧ ∀ b, M.mem b B →
      ∃ t, M.mem t (q 2) ∧ AppendAt M (q 3) (q 0) b t)
    (by unfold AppendAt; sets16410)
  change ∀ a, M.mem a P ↔ M.mem a X ∧ LargePred M U (fun b =>
    ∃ t, M.mem t D ∧ AppendAt M n a b t) at p
  rcases dec P (fun a ha => ((p a).mp ha).1) with hP|⟨A,hA,bad⟩
  · exact .inl ((hν _).mpr ⟨sd,P,hP,fun a ha => ((p _).mp ha).2⟩)
  · refine .inr ⟨E,(hν _).mpr ⟨fun t ht => ((e _).mp ht).1,A,hA,?_⟩,
      fun t ht => ((e _).mp ht).2⟩
    intro a ha
    have ma := scope _ _ hA ha
    obtain ⟨B,s⟩ := M.cut k (push a (push D (M.env n)))
      (fun q => ∃ t, M.mem t (q 2) ∧ AppendAt M (q 3) (q 1) (q 0) t)
      (by unfold AppendAt; sets16410)
    change ∀ b, M.mem b B ↔ M.mem b k ∧ ∃ t, M.mem t D ∧ AppendAt M n a b t at s
    rcases hU.decide B (fun b hb => ((s b).mp hb).1) with hB|⟨C,hC,away⟩
    · have ax : M.mem a X := (hX _).mpr ma
      exact (bad _ ha ((p a).mpr ⟨ax,B,hB,fun b hb => ((s b).mp hb).2⟩)).elim
    · refine ⟨C,hC,fun b hb => ?_⟩
      have bk := hU.sets _ hC _ hb
      obtain ⟨t,mt,at'⟩ := appendAt_exists ma bk
      exact ⟨t,(e _).mpr ⟨(hY _).mpr mt,fun dt =>
        away _ hb ((s _).mpr ⟨bk,t,dt,at'⟩)⟩,at'⟩

end IU13B1.Large
