import MBV.FilLift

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

/-- Simultaneous choices of copies on the occupied part of D. -/
structure Choices (used : W → B) where
  pick : ∀ i : CardTail ρ k true, W → S (entry i) → B
  funs : ∀ i, Functional (pick i)
  valid : ∀ i x, H.node x = i → ∀ j, used x ⊓ pick i x j ≤ (K i).valid x j
  early : ∀ i x, H.node x = i → ∀ j y, H.lvl y < entry i →
    pick i x j ⊓ (H.induced used).bit x y ≤ (K i).allow x j (y,none)
  here : ∀ i x, H.node x = i → ∀ j y, H.node y = i → ∀ l,
    pick i x j ⊓ pick i y l ⊓ (H.induced used).bit x y ≤ (K i).allow x j (y,some l)
  tiny : ∀ i x, H.node x = i → H.val x < θ →
    ∀ j y l, used x ⊓ pick i x j ⊓ (K i).allow x j (y,l) ≤ used y

theorem make_choices (used : W → B)
    (low : ∀ x, upperDegree ((H.induced used).bit x) (S (H.val x)) = ⊤) :
    Nonempty (Choices K used) := by
  choose p f v e h t using fun i => (K i).realize used low
  exact ⟨p,f,v,e,h,t⟩

variable {K} {used : W → PosetRO P}
namespace Choices
variable (a : Choices K used)
def read (v : U) : B :=
  if H.node v.2.1 = v.1 then a.pick v.1 v.2.1 v.2.2 else ⊥

theorem site {v : U} (h : a.read v ≠ ⊥) : H.node v.2.1 = v.1 := by
  by_contra n
  exact h (ite_eq_right n)

theorem live (v : U) : used v.2.1 ⊓ a.read v ≤ liveCopy K v := by
  by_cases e : a.read v = ⊥
  · simp only [e,inf_bot_eq,bot_le]
  rw [read,ite_eq_left (a.site e), liveCopy,ite_eq_left (a.site e)]
  exact a.valid _ _ (a.site e) _

theorem passes (v w : U) :
    a.read v ⊓ a.read w ⊓ (H.induced used).bit v.2.1 w.2.1 ≤ asks K v w := by
  by_cases hv : a.read v = ⊥
  · simp only [hv,bot_inf_eq,bot_le]
  by_cases hw : a.read w = ⊥
  · simp only [hw,inf_bot_eq,bot_inf_eq,bot_le]
  have av := a.site hv
  have aw := a.site hw
  rw [read,ite_eq_left av,read,ite_eq_left aw]
  rcases v with ⟨i,x,j⟩
  rcases w with ⟨n,y,l⟩
  change H.node x = i at av
  change H.node y = n at aw
  rcases lt_trichotomy (entry i) (entry n) with lt|eq|lt
  · exact le_top.trans_eq (ite_eq_left lt).symm
  · obtain rfl := node_inj eq
    simp only [asks,lt_self_iff_false,ite_false,stamp_same]
    exact a.here i x av j y aw l
  · have h : H.lvl y < entry i := by unfold FirstHost.lvl; rw [aw]; exact lt
    have ne : n ≠ i := fun e => lt.ne (congrArg entry e)
    simp only [asks,ite_eq_right lt.not_gt,stamp_other ne]
    exact (inf_le_inf inf_le_left le_rfl).trans (a.early i x av j y h)

theorem survive (v w : U) :
    a.read v ⊓ a.read w ⊓ (H.induced used).bit v.2.1 w.2.1 ≤ (raw K).bit v w := by
  refine le_inf (le_inf (le_inf ?_ ?_) (le_inf (a.passes v w) ?_)) (inf_le_right.trans inf_le_right)
  · exact (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans inf_le_left)).trans (a.live v)
  · exact (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)).trans (a.live w)
  rw [inf_comm (a.read v),(H.induced used).symm]
  exact a.passes w v

#print axioms make_choices
#print axioms passes
#print axioms survive
end Choices
end ListBook
end MixedBV
end
