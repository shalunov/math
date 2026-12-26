import MBV.BdBranch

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

/-- Every downward edge occupies a port. Below the cut this port has
a small index. Above the cut the new body supplies its own label. -/
theorem branch_cover {l : Levels ρ} (cap : Capped l G) (x y : V) :
    r.down x y ≤ ⨆ b, branch lt r O M x y b := by
  have edge : r.down x y ≤ G.bit x y := le_sup_left.trans_eq (r.edges x y).symm
  rw [← top_inf_eq (r.down x y),← degreePart_cover cap x,iSup_inf_eq]
  apply iSup_le
  intro d
  have ports := (inf_le_inf_left (starDegree G x d) edge).trans (O.range x d y)
  apply (le_inf le_rfl ports).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  by_cases small : degValue d ≤ θ
  · obtain ⟨a,eq⟩ := smallPort_hit (hr := hr) lt d small k
    have lo : starDegree G x d ≤ low θ G x :=
      le_iSup (fun e : {e : D // degValue e ≤ θ} => starDegree G x e.val) ⟨d,small⟩
    apply le_iSup_of_le (.inl a)
    rw [branch,inside,eq]
    exact inf_le_inf (inf_le_inf lo le_rfl) le_rfl
  have high : starDegree G x d ≤ (low θ G x)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    rw [disjoint_iff_inf_le,low,inf_iSup_eq]
    apply iSup_le
    intro e
    exact disjoint_iff_inf_le.mp (degreePart_disjoint _ d e.val (fun he => small (he ▸ e.property)))
  have choices : (⨆ t, selected lt r O M y t) = ⊤ := M.all _
  rw [← inf_top_eq (degreePart _ _ ⊓ _ ⊓ _),← choices,inf_iSup_eq]
  apply iSup_le
  intro t
  exact le_iSup_of_le (.inr (starPos hr d k,t))
    (inf_le_inf (inf_le_inf (inf_le_inf high le_rfl) le_rfl) le_rfl)

#check branch_cover
#print axioms branch_cover
end Wood
end MixedBV
end
