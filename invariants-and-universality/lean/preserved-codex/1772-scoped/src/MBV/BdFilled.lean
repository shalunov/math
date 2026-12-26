import MBV.BdEdges
import MBV.BdReverse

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

variable {f : S ρ → S ρ → PosetRO P}
  (on : ∀ x i, f x i ≤ mark lt r O L M x i)
  (closed : ∀ x i, L.par i ≠ i → f x i ≤ ⨆ y, f y (L.par i) ⊓ r.down y x)
  (step : ∀ x i y b, f x i ⊓ branch lt r O M x y b ≤ f y (L.child i b))
include lt r O L M on closed step

/-- At a low image every receiving neighbor is an actual image, even
for zero and finite labels. This includes the parent in the ambient star. -/
theorem filled (x i : V) {c : B} {d : D} (sm : degValue d ≤ θ)
    (cf : c ≤ f x i) (cd : c ≤ starDegree G x d) (j : V) :
    c ⊓ (H).bit i j ≤ ⨆ y, f y j ⊓ G.bit x y := by
  apply (inf_le_inf_left c (host_bound L ok i j)).trans
  rw [inf_sup_left]
  refine sup_le ?_ ?_
  · split
    · next h =>
        rw [← h.1]
        apply (inf_le_left.trans (cf.trans (closed x i (h.1.trans_ne h.2.symm)))).trans
        exact iSup_mono fun y => inf_le_inf_left _
          (le_sup_right.trans_eq (r.edges x y).symm)
    rw [inf_bot_eq]
    exact bot_le
  rw [inf_iSup_eq]
  refine iSup_le fun b => ?_
  have cm := cf.trans (on x i)
  rcases b with ⟨b,rfl⟩
  rcases b with a|⟨v,t⟩
  · change c ⊓ ok i (.inl a) ≤ _
    have eq := Plain.subcontext cm (low_read lt r O L M x i a)
    rw [← eq,inf_iSup_eq]
    exact iSup_mono fun y => le_inf ((inf_le_inf cf le_rfl).trans (step x i y _))
      (inf_le_right.trans ((branch_live lt r O M x y _).trans
        (le_sup_left.trans_eq (r.edges x y).symm)))
  by_cases h : c ⊓ ok i (.inr (v,t)) = ⊥
  · exact h.le.trans bot_le
  obtain ⟨e,he,_,z⟩ := high_evidence (hr := hr) L M i c v t h
  have ne : d ≠ e := fun h => he.not_ge (h ▸ sm)
  have g := (le_inf cm cd).trans (gate_degree lt r O L M x i d)
  exact (z (disjoint_iff.mp ((gate_disjoint L M i d e ne).mono_left g))).elim


theorem ambient (hi : ℵ₀ ≤ θ) {l : Levels ρ} (cap : Capped l G)
    (single : ∀ x i j, i ≠ j → Disjoint (f x i) (f x j))
    (inj : ∀ x y i, x ≠ y → Disjoint (f x i) (f y i)) (x i : V) :
    ReverseNeighbors (f x i) G H x i := by
  apply local_reverse single inj
  intro p hp
  obtain ⟨q,hq,d,hd⟩ := condition_choose (p := p)
    (le_top.trans (degreePart_cover cap x).ge)
  have cf := (condition_mono hq).trans hp
  refine ⟨q,hq,?_⟩
  rcases le_or_gt (degValue d) θ with sm|big
  · exact Or.inl (filled lt r O L M on closed step x i sm cf hd)
  have g := (le_inf (cf.trans (on x i)) hd).trans (gate_degree lt r O L M x i d)
  exact Or.inr ⟨degValue d,hd,high_small (hr := hr) L M hi i big g⟩
#check ambient
#print axioms filled
#print axioms ambient
end Wood
end MixedBV
end
