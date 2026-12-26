import MBV.BdSize
import MBV.BdSend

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
open scoped Classical
namespace Wood
variable {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage
local notation "T" => S (succ θ)
local notation "D" => DegCode ρ
local notation "A" => S θ

variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)} {hr : ℵ₀ ≤ ρ}
    (lt : θ < ρ) (r : Rooted G) (O : OrderedStars G hr)
    (L : Layout ρ θ) (M : Bodies P ρ θ)
local notation "ok" => allow (hr := hr) L M
local notation "H" => host L ok
local notation "m" => mark lt r O L M
local notation "br" => branch lt r O M

theorem low_read (x i : V) (a : A) :
    m x i ⊓ (⨆ y, br x y (.inl a)) = m x i ⊓ ok i (.inl a) :=
  (mark_iff lt r O L M (x := x) (i := i)).mp le_rfl [] (.inr a)

theorem approved {l : Levels ρ} (cap : Capped l G) (x i y : V) (b : Branch ρ θ) :
    m x i ⊓ br x y b ≤ ok i b := by
  rcases b with a|⟨v,t⟩
  · exact (inf_le_inf_left _ (le_iSup (fun z => br x z (.inl a)) y)).trans
      ((low_read lt r O L M x i a).le.trans inf_le_right)
  let c := m x i ⊓ br x y (.inr (v,t))
  have lo : c ≤ (low θ G x)ᶜ := inf_le_right.trans
    (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have port : c ≤ O.port x v y := inf_le_right.trans (inf_le_left.trans inf_le_right)
  change c ≤ _
  suffices h : (⨆ d : D, starDegree G x d) ⊓ c ≤ ok i (.inr (v,t)) by
    rwa [show (⨆ d : D, starDegree G x d) = ⊤ from degreePart_cover cap x,top_inf_eq] at h
  rw [iSup_inf_eq]
  refine iSup_le fun d => ?_
  by_cases sm : degValue d ≤ θ
  · have ld : starDegree G x d ≤ low θ G x := le_iSup_of_le
      (⟨d,sm⟩ : {d : D // degValue d ≤ θ}) le_rfl
    exact (disjoint_iff_inf_le.mp ((disjoint_compl_right (a := low θ G x)).mono ld lo)).trans bot_le
  have bound : starDegree G x d ⊓ c ≤ ⨆ k, O.port x (starPos hr d k) y :=
    (inf_le_inf le_rfl (port.trans (O.live _ _ _))).trans (O.range x d y)
  by_cases sl : slot (hr := hr) d v
  · rw [allow]
    apply le_iSup_of_le (⟨d,lt_of_not_ge sm,sl⟩ : {d : D // θ < degValue d ∧ slot (hr := hr) d v})
    exact (le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans
      (gate_degree lt r O L M x i d)
  have cut : Disjoint (⨆ k, O.port x (starPos hr d k) y) (O.port x v y) := by
    apply disjoint_iff_inf_le.mpr
    rw [iSup_inf_eq]
    exact iSup_le fun k => disjoint_iff_inf_le.mp (O.once x y _ _ (fun e => sl ⟨k,e⟩))
  exact (le_inf bound (inf_le_right.trans port)).trans ((disjoint_iff_inf_le.mp cut).trans bot_le)

variable {f : S ρ → S ρ → PosetRO P}
theorem rising_edges {l : Levels ρ} (cap : Capped l G)
    (total : ∀ x, (⨆ i, f x i) = ⊤) (on : ∀ x i, f x i ≤ m x i)
    (step : ∀ x i y b, f x i ⊓ br x y b ≤ f y (L.child i b)) (x y : V) :
    G.bit x y ≤ ⨆ i, ⨆ j, f x i ⊓ f y j ⊓ (H).bit i j := by
  have down (u v : V) : r.down u v ≤ ⨆ i, ⨆ j, f u i ⊓ f v j ⊓ (H).bit i j := by
    apply (branch_cover lt r O M cap u v).trans
    refine iSup_le fun b => ?_
    rw [← top_inf_eq (br u v b),← total u,iSup_inf_eq]
    refine iSup_le fun i => le_iSup_of_le i (le_iSup_of_le (L.child i b) ?_)
    exact le_inf (le_inf inf_le_left (step _ _ _ _))
      ((inf_le_inf (on u i) le_rfl).trans
        ((approved lt r O L M cap u i v b).trans (host_live L ok i b)))
  rw [r.edges]
  apply sup_le (down x y)
  apply (down y x).trans
  refine iSup_le fun j => iSup_le fun i => le_iSup_of_le i (le_iSup_of_le j ?_)
  rw [inf_comm (f y j),(H).symm j i]
#print axioms approved
#print axioms rising_edges
end Wood
end MixedBV
end
