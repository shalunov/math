import LockedComparison1634
import Mathlib.Order.Hom.CompleteLattice

/-! The higher powers require only density, a bound on antichains,
and the image of the old membership vectors. In particular this
count does not apply the ccc theorem to the whole forcing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1634.Borel
open IU.Model1636 IU.Root.Ch17.JointGroups
variable {A B : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

theorem preserve_bits (j : CompleteLatticeHom A B) {κ : Cardinal.{0}}
    (f g : C κ → A) :
    beq (bitsName (j ∘ f)) (bitsName (j ∘ g)) = j (beq (bitsName f) (bitsName g)) := by
  simp only [bitsName_eq, map_iInf, map_inf, himp_eq, map_sup, map_compl', Function.comp_apply]

def Width (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∀ s : Set B, IsAntichainBV s → #s ≤ lam

theorem composite_transfer [Nontrivial B] (h : GCH₀) (hd : DensityLE B theta) (hw : Width B) :
    Result B theta := by
  have t : IU1635.Hyp lam theta nu := locked_hyp h
  apply (((exactTransfer theta t.big).1 B).2.2 hd).1
  intro s hs hn
  exact le_antisymm ((power_le_power_left (aleph0_pos.trans_le t.big).ne'
    (hw s hs)).trans_eq t.power)
    (self_le_power _ (Cardinal.one_le_iff_ne_zero.mpr (mk_set_ne_zero_iff.mpr hn)))

theorem lifted_power [Nontrivial B] {P : Type} [Preorder P]
    (h : GCH₀) (j : CompleteLatticeHom (PosetRO P) B)
    (hd : DensityLE B theta) (hw : Width B)
    {κ : Cardinal.{0}} (hk : κ ≤ lam) (hκ : IU1635.PowerEq P κ theta) :
    Power B κ theta := by
  have t : IU1635.Hyp lam theta nu := locked_hyp h
  have ht : #B ^ κ ≤ theta :=
    (power_le_power_right (composite_transfer h hd hw).size).trans
      ((power_le_power_left (aleph0_pos.trans_le t.big).ne' hk).trans_eq t.power)
  obtain ⟨E,hE,hsmall⟩ := power_upper t.big ht
  obtain ⟨f,hf⟩ := ownerWitness hκ
  refine ⟨E,hE,hsmall,power_lower hw t.omega t.large (fun i => j ∘ f i)
    (mk_ord_toType theta) ?_ E hE⟩
  intro x y hxy
  rw [preserve_bits,hf x y hxy,map_bot]

theorem composite_powers [Nontrivial B] (h : GCH₀)
    {g : IU1635.Gates theta nu} {L : IntervalLadderSystem lam nu}
    (hi : Intermediate (PosetRO g.Full) L)
    (j : CompleteLatticeHom (PosetRO g.Full) B) (hd : DensityLE B theta) (hw : Width B) :
    Power B nu theta ∧ Power B lam theta :=
  ⟨lifted_power h j hd hw (locked_hyp h).nu.le hi.2.1,
    lifted_power h j hd hw le_rfl hi.2.2.1⟩

/-- The final real domain strictly exceeds the old one. A single
new stream differs on the unit from every stream in the image.
This rules out a two-valued reinterpretation of the intermediate input. -/
theorem new_stream (j : CompleteLatticeHom A B)
    (hi : FinalPower A ℵ₀ nu) (hc : Power B ℵ₀ lam) :
    ∃ x : RealName B, ∀ y : RealName A, equal x (j ∘ y) = ⊥ := by
  obtain ⟨u,hu⟩ := hi.1
  have hl : nu < lam := (lt_succ _).trans_eq succ_nu
  obtain ⟨t,ht⟩ := freshBits hc ((mk_ord_toType nu).trans_lt hl) (fun i => j ∘ u i)
  obtain ⟨e⟩ := natAxis.{0}
  refine ⟨fun n => t (e ⟨n⟩),fun y => ?_⟩
  let v (i : C (ℵ₀ : Cardinal.{0})) := y (e.symm i).down
  have hv : (fun n => j (v (e ⟨n⟩))) = j ∘ y := by
    funext n
    simp only [v,e.symm_apply_apply,Function.comp_apply]
  have he : (⨆ i, beq (bitsName (j ∘ v)) (bitsName (j ∘ u i))) = ⊤ := by
    simp only [preserve_bits]
    rw [← map_iSup]
    simp only [bitsName_eq]
    exact (congrArg j (hu v)).trans (map_top j)
  rw [← hv]
  apply bot_unique
  rw [← inf_top_eq (equal _ _),← he,inf_iSup_eq]
  refine iSup_le fun i => ?_
  have ht' := ht i
  rw [← eqBits e] at ht' ⊢
  exact (eq_trans inf_le_left inf_le_right).trans ht'.le

end IU1634.FaceRead
