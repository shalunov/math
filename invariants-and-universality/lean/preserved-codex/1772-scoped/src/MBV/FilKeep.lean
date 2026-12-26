import MBV.FilPick
import MBV.FilStamp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true
variable {W : Type u} {θ : Cardinal.{u}} {H : FirstHost P ρ k W}
open scoped Classical
namespace ListBook
local notation "S" => DeltaCount.Stage
local notation "U" => Copies ρ k W
variable (K : ∀ i : CardTail ρ k true, ListBook H θ i)

theorem medium (v : U) (own : H.node v.2.1 = v.1)
    (hi : θ ≤ H.val v.2.1) (lo : H.val v.2.1 < entry v.1) :
    keep K v = ⊤ := by
  have m := (K v.1).small v.2.1 own lo v.2.2
  rw [max_eq_right hi] at m
  obtain ⟨f,hf,eq⟩ := m
  have hb : upperDegree ((K v.1).allow v.2.1 v.2.2) (S (H.val v.2.1)) = ⊤ :=
    top_unique (le_iSup
      (fun a : LocalList ((K v.1).allow v.2.1 v.2.2) (S (H.val v.2.1)) => a.piece)
      ⟨⊤,f,hf,fun y => inf_le_right.trans_eq (eq y).symm⟩)
  exact top_unique (projected_bound (stamp v.1) ⊤ hb
    (fun w => inf_le_right.trans (local_rule K lo w)) (fun y z => mark_disjoint K v y z lo))

variable {K} {used : W → PosetRO P}
namespace Choices
variable (a : Choices K used)

/-- At the bottom the first-sort menu is exact. Every possible neighbor
projects back into the occupied part, with at most one copy per name. -/
theorem keep_bottom (hk : θ < k) (v : U) (tiny : H.val v.2.1 < θ)
    (lo : upperDegree ((H.induced used).bit v.2.1) (S (H.val v.2.1)) = ⊤) :
    used v.2.1 ⊓ a.read v ≤ keep K v := by
  by_cases e : a.read v = ⊥
  · simp [e]
  have own := a.site e
  have hv := tiny.trans (hk.trans_le v.1.property.1)
  refine projected_bound (fun y : U => y.2.1) _ lo ?_ (fun y z => bottom_disjoint K hk v y z tiny)
  intro w
  refine le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_right.trans inf_le_right)
  rw [read,ite_eq_left own]
  exact (inf_le_inf le_rfl (local_rule K hv w)).trans
    (a.tiny _ _ own tiny v.2.2 w.2.1 (stamp v.1 w).2)

theorem retained (hi : ℵ₀ ≤ θ) (hk : θ < k) (hs : #I ≤ k)
    (lo : ∀ x, upperDegree ((H.induced used).bit x) (S (H.val x)) = ⊤) (v : U) :
    used v.2.1 ⊓ a.read v ≤ keep K v := by
  by_cases e : a.read v = ⊥
  · simp [e]
  rcases lt_or_ge (H.val v.2.1) θ with low|high
  · exact a.keep_bottom hk v low (lo _)
  rcases lt_or_ge (H.val v.2.1) (entry v.1) with med|big
  · exact le_top.trans_eq (medium K v (a.site e) high med).symm
  exact le_top.trans_eq (raw_high K (hi.trans hk.le) hs v big).symm

#print axioms medium
#print axioms keep_bottom
#print axioms retained
end Choices
end ListBook
end MixedBV
end
