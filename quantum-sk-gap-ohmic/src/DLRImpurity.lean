module
public import DLRBulk


/-! Impurity -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {g : Grid} {R η β : ℝ}

theorem matrixMoveP {n : ℕ} {δ : ℝ} {x y : SiteX n → ℝ}
    (u : regular δ x) (v : regular δ y) (Γ h : ℝ) (K : ℝ → ℝ) :
    spinMatrix Γ δ h K x = spinMatrix Γ δ h K y := by
  have eq : Transfer.weight Γ δ h K x = Transfer.weight Γ δ h K y := by
    funext a
    unfold regular at u v
    simp only [Transfer.weight,u,v]
  have e : gibbs Γ δ h K x = gibbs Γ δ h K y := by funext a; simp only [gibbs,eq]
  rw [spinMatrix,e];rfl

/-- The open mesh comparison at an arbitrary fixed finite bias, including zero.
    Only the two distances of the first site are needed. -/
theorem uniformBulkP [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (kg : (∫ t, K t) < Γ) (law : DLRP Γ h K μ ν) (R ε : ℝ) (e : 0 < ε) :
    ∃ D : ℝ, ∀ᶠ n in atTop, ∀ i j : SiteAt g n, |lagX g n i j| ≤ R →
      D ≤ g.step n * i.val → D ≤ g.step n * ((g.edges n:ℝ)-i.val) →
      |densityX (finiteSpin g Γ h K) n i j - spinCovP ν 0 (lagX g n i j)| ≤ ε := by
  by_contra b
  have bad (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ ∃ i j : SiteAt g n, |lagX g n i j| ≤ R ∧
      (m:ℝ) ≤ g.step n * i.val ∧ (m:ℝ) ≤ g.step n * ((g.edges n:ℝ)-i.val) ∧
      ε < |densityX (finiteSpin g Γ h K) n i j - spinCovP ν 0 (lagX g n i j)| := by
    obtain ⟨n,q,w⟩ := frequently_atTop.mp (not_eventually.mp (not_exists.mp b (m:ℝ))) m
    push Not at w
    exact ⟨n,q,w⟩
  choose N d f using bad
  choose i j u l r x using f
  have lim : Tendsto N atTop atTop := tendsto_atTop_mono d tendsto_id
  let k : Grid := {
    edges := fun m => g.edges (N m)
    root := i
    step := fun m => g.step (N m)
    pos := fun m => g.pos (N m)
    fine := g.fine.comp lim
    left := tendsto_atTop_mono l tendsto_natCast_atTop_atTop
    right := tendsto_atTop_mono r tendsto_natCast_atTop_atTop }
  have y (m : ℕ) : lagX g (N m) (i m) (j m) = site k m (j m) :=
    sites g (N m) (i m) (j m)
  have v (m : ℕ) : |site k m (j m)| ≤ R := by rw [← y];exact u m
  have o := boundedLagsP k a sk hi kg law ((abs_nonneg _).trans (v 0)) e j v
  obtain ⟨m,q⟩ := o.exists
  have z : finiteSpin g Γ h K (N m) = finiteSpin k Γ h K m :=
    matrixMoveP (sites g (N m)) (sites k m) Γ h K
  have w := x m
  rw [y,densityX,z] at w
  exact w.not_ge q

variable {G : ℝ → ℝ}
theorem physicalOpen (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (kg : (∫ t, K t) < Γ) (p : TelegraphP Γ h K G) : openImpurity g Γ h K G := by
  obtain ⟨μ,ν,m,n,w,q⟩ := p
  intro R ε e
  obtain ⟨D,d⟩ := uniformBulkP g a sk hi kg w R ε e
  refine ⟨D,?_⟩
  filter_upwards [d] with l v
  intro i j u x y _ _
  rw [q]
  exact v i j u x y

theorem physicalLocal (g : Grid) (a : 0 < Γ) (sk : Spectral K) (hi : Integrable K)
    (kg : (∫ t, K t) < Γ) (s : Spectral G) (p : TelegraphP Γ h K G) :
    LocalInput g Γ h K G :=
  localFromOpen a sk hi kg s (physicalOpen g a sk hi kg p)

end Marked
end
end


#check Marked.matrixMoveP
#print axioms Marked.matrixMoveP
#check Marked.uniformBulkP
#print axioms Marked.uniformBulkP
#check Marked.physicalOpen
#print axioms Marked.physicalOpen
#check Marked.physicalLocal
#print axioms Marked.physicalLocal
