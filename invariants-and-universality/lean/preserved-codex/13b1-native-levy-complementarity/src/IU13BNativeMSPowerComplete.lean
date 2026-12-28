import IU13BNativeMSPowers

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def CompleteOn (M : ZFCModel.{0}) (k μ : M.obj) : Prop :=
  ∀ d g, M.mem d k → M.Map g d μ →
    ∃ D, M.mem D μ ∧ ∀ i, M.mem i d → M.sub D (M.app g i)

theorem finite_measure_successor_complete {k U n μ X ν : M.obj}
    (hU : Ultra M k U) (hμ : CompleteOn M k μ)
    (hX : ∀ t, M.mem t X ↔ M.Map t (M.succ n) k)
    (loc : ∀ A a, M.mem A μ → M.mem a A → M.Map a n k)
    (hν : FiniteSuccSpec M n U μ X ν) : CompleteOn M k ν := by
  intro d g dk gm
  obtain ⟨R,r⟩ := M.relate d μ (push U (push n (M.env g)))
    (fun q => ∀ a, M.mem a (q 1) → ∃ B, M.mem B (q 2) ∧
      ∀ b, M.mem b B → ∃ D t, M.atPair (q 4) (q 0) D ∧
        M.mem t D ∧ AppendAt M (q 3) a b t) (by unfold AppendAt; sets16410)
  change M.Rel d μ R (fun i A => ∀ a, M.mem a A → ∃ B, M.mem B U ∧
    ∀ b, M.mem b B → ∃ D t, M.atPair g i D ∧ M.mem t D ∧ AppendAt M n a b t) at r
  obtain ⟨W,w,h⟩ := select r (by
    intro i hi
    obtain ⟨_,A,hA,p⟩ := (hν _).mp (gm.2 _ hi).1
    refine ⟨A,hA,fun a ha => ?_⟩
    obtain ⟨B,hB,t⟩ := p _ ha
    exact ⟨B,hB,fun b hb => by
      obtain ⟨t,ht,e⟩ := t _ hb
      exact ⟨_,t,(gm.2 _ hi).2,ht,e⟩⟩)
  obtain ⟨A,hA,cut⟩ := hμ d W dk w
  obtain ⟨D,hD⟩ := M.cut X (push d (M.env g))
    (fun q => ∀ i, M.mem i (q 1) → ∀ B, M.atPair (q 2) i B →
      M.mem (q 0) B) (by sets16410)
  change ∀ t, M.mem t D ↔ M.mem t X ∧ ∀ i, M.mem i d →
    ∀ B, M.atPair g i B → M.mem t B at hD
  refine ⟨D,(hν _).mpr ⟨fun t ht => ((hD _).mp ht).1,A,hA,?_⟩,
    fun i hi t ht => ((hD _).mp ht).2 _ hi _ (gm.2 _ hi).2⟩
  intro a ha
  obtain ⟨S,s⟩ := M.relate d U (push a (push n (M.env g)))
    (fun q => ∀ b, M.mem b (q 1) → ∃ X t, M.atPair (q 4) (q 0) X ∧
      M.mem t X ∧ AppendAt M (q 3) (q 2) b t) (by unfold AppendAt; sets16410)
  change M.Rel d U S (fun i B => ∀ b, M.mem b B → ∃ X t, M.atPair g i X ∧
    M.mem t X ∧ AppendAt M n a b t) at s
  obtain ⟨Y,y,hY⟩ := select s (fun i hi => h _ hi _ (cut _ hi _ ha))
  obtain ⟨B,hB,bc⟩ := hU.complete d Y dk y
  refine ⟨B,hB,fun b hb => ?_⟩
  have am := loc _ _ hA ha
  obtain ⟨t,tm,ta⟩ := appendAt_exists am (hU.sets _ hB _ hb)
  refine ⟨t,(hD _).mpr ⟨(hX _).mpr tm,?_⟩,ta⟩
  intro i hi X' edge
  obtain ⟨C,t',ge,ct,ap⟩ := hY _ hi _ (bc _ hi _ hb)
  rw [←map_at gm ge,map_at gm edge] at ct
  have tx := ((hν _).mp ((map_at gm edge) ▸ (gm.2 _ hi).1)).1 _ ct
  exact (appendAt_unique tm ((hX _).mp tx) am ta ap).symm ▸ ct

end IU13B1.Large
