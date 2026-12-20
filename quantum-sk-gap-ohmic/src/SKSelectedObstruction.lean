module
public import SKDeficitDraws

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

variable {D : Kern}

def matchedIdentities (Γ β γ : ℝ) (X : Kern) (N : ℕ → ℕ) (v : ℕ → ℕ → ℝ) :=
  assSequence Γ β γ X N v ∧ ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ i in atTop, ggAt Γ β γ X (N i) (v i) (k+1) δ

theorem selected_obstruction (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (w : 0 < ringDeficit Γ β 0 D) :
    let X := shiftedMark (β^2/4) 0 D
    (∃ N v, matchedIdentities Γ β γ X N v) ∧
    ∃ e b u q δ : ℝ, 0 < e ∧ 0 < b ∧ 0 < u ∧ q ∈ Set.Ioc (0:ℝ) 1 ∧ 0 < δ ∧
    ∀ N v, matchedIdentities Γ β γ X N v →
      ∀ᶠ i in atTop, b < (powerLaw (N i)).real (liveCounter Γ β γ X (N i) (v i) e u q δ) := by
  intro X
  let e := ringDeficit Γ β 0 D / 4
  have p : 0 < e := by unfold e;positivity
  obtain ⟨b,u,q,δ,r,o,j,l,f,y,t⟩ := deficit_draws hg hb h.2 p
  exact ⟨selected_gg hg hb h d,e,b,u,q,δ,p,o,j,l,f,
    fun N v s => t 0 (by simpa using y.le) D d (by unfold e;linarith) N v s.1⟩

def matchedRowTest (Γ β γ : ℝ) (D : Kern) :=
  let X := shiftedMark (β^2/4) 0 D
  ∀ u : ℝ, 0 < u → ∀ b : ℝ, 0 < b → ∃ N v, matchedIdentities Γ β γ X N v ∧
    ∃ᶠ i in atTop, (powerLaw (N i)).real (excludedDraws Γ β γ X (N i) u (v i)) ≤ b

theorem selected_state (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (m : matchedRowTest Γ β γ D) :
    physicalF Γ β (ringField β 1 D) = ringFree Γ β (ringField β 1 D) ∧
      ringState Γ β 1 D := by
  apply unmarked_state hg hb d
  by_contra! w
  obtain ⟨_,e,b,u,q,δ,_,o,j,_,_,t⟩ := selected_obstruction hg hb h d w
  obtain ⟨N,v,s,l⟩ := m u j b o
  obtain ⟨i,r,g⟩ := (l.and_eventually (t N v s)).exists
  exact g.not_ge (le_trans (measureReal_mono (fun z y => y.2.2.1) (measure_ne_top _ _)) r)

-- REPORTS
end SK
end
end
#check SK.selected_obstruction
#print axioms SK.selected_obstruction
#check SK.selected_state
#print axioms SK.selected_state
