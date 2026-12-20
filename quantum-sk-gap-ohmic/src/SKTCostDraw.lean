module
public import SKTPeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def rootPick (b m l : ℕ) : Fin b ⊕ Wind (b*m) l → Wind (b*m) (l+1)
  | .inl i => (0,twigKeys m i)
  | .inr e => (e.1.succ,e.2)

theorem root_inj (b m l : ℕ) [NeZero m] : Function.Injective (rootPick b m l) := by
  rintro (a|⟨t,S⟩) (a'|⟨t',S'⟩) <;>
    simp [rootPick,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),
      (keys_inj m b).eq_iff]

def rootDraw (z : Wind (b*m) (l+1) → ℝ) :
    (Fin b → ℝ) × (Wind (b*m) l → ℝ) :=
  ((fun i => z (0,twigKeys m i)),fun e => z (e.1.succ,e.2))

theorem root_law (b m l : ℕ) [NeZero m] :
    MeasurePreserving (@rootDraw m l b) (white _) ((white _).prod (white _)) :=
  (white_pair ..).comp (white_crop (root_inj b m l))

def belowDraw (i : Fin b) (z : Wind (b*m) l → ℝ) (e : Wind m l) :=
  z (e.1, e.2.map (twig m i))

theorem below_law (m l : ℕ) (i : Fin b) :
    MeasurePreserving (@belowDraw m l b i) (white _) (white _) := by
  apply white_crop (f:=fun e : Wind m l => (e.1, e.2.map (twig m i)))
  rintro ⟨a,S⟩ ⟨a',S'⟩
  simp [(Finset.map_injective (twig m i)).eq_iff]

def costMove (c : LeafCode m) (r : ℕ → ℝ)
    (z : (Fin b → ℝ) × (Wind (b*m) l → ℝ)) :=
  logPool (fun i => r 0 * z.1 i + treeCost c (shiftSeq r) (belowDraw i z.2))

theorem cost_step [NeZero m] [NeZero b] (c : LeafCode m) (r : ℕ → ℝ)
    (z : Wind (b*m) (l+1) → ℝ) :
    treeCost (graftCode b c) r z = costMove c r (rootDraw z) := by
  unfold treeCost
  rw [pool_tree]
  simp only [trail_step,pool_shift,costMove,rootDraw,treeCost,Function.comp_def,twigTail]
  rfl

theorem light_cost_move (b l : ℕ) [NeZero b] [NeZero m] (c : LeafCode m) (r : ℕ → ℝ) :
    lightLog ((white (Fin b)).prod (white (Wind (b*m) l))) (costMove c r) := by
  unfold costMove
  apply light_pool
  intro i
  exact light_add (light_pull (f:=fun z : Fin b → ℝ => r 0*z i) measurePreserving_fst (light_draw i (r 0)))
    (light_pull ((below_law m l i).comp measurePreserving_snd) (light_cost c (shiftSeq r) l))

theorem light_fixed_move [NeZero b] [NeZero m] (c : LeafCode m) (r : ℕ → ℝ)
    (x : Fin b → ℝ) (l : ℕ) :
    lightLog (white (Wind (b*m) l)) (fun y => costMove c r (x,y)) := by
  unfold costMove
  apply light_pool
  intro i
  exact light_add (light_const _ (r 0*x i)) (light_pull (below_law m l i) (light_cost c (shiftSeq r) l))

-- REPORTS
end SK
end
end
#check SK.root_inj
#print axioms SK.root_inj
#check SK.root_law
#print axioms SK.root_law
#check SK.below_law
#print axioms SK.below_law
#check SK.cost_step
#print axioms SK.cost_step
#check SK.light_cost_move
#print axioms SK.light_cost_move
#check SK.light_fixed_move
#print axioms SK.light_fixed_move
