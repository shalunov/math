module
public import SKTTreeLight

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


variable {F G : ℝ → ℝ}

def moveIndex (n m l : ℕ) (i : Fin b) : Fin n ⊕ (Fin n × Wind m l) → Fin n × Wind (b*m) (l+1)
  | .inl a => (a,0,twigKeys m i)
  | .inr (a,e) => (a,twigTail i e)

theorem move_inj (n m l : ℕ) (i : Fin b) : Function.Injective (moveIndex n m l i) := by
  rintro (a|⟨a,t,S⟩) (a'|⟨a',t',S'⟩) <;>
    simp [moveIndex,twigTail,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),
      (Finset.map_injective (twig m i)).eq_iff]

def moveDraw (i : Fin b) (z : Fin n × Wind (b*m) (l+1) → ℝ) :
    (Fin n → ℝ) × (Fin n × Wind m l → ℝ) :=
  ((fun a => z (a,0,twigKeys m i)),fun y => z (y.1,twigTail i y.2))

theorem move_law (n m l : ℕ) (i : Fin b) :
    MeasurePreserving (@moveDraw n m l b i) (white _) ((white _).prod (white _)) :=
  (white_pair ..).comp (white_crop (move_inj n m l i))

theorem num_step [NeZero m] [NeZero b] (c : LeafCode m) (r : ℕ → ℝ)
    (F : ℝ → ℝ) (x : Fin n → ℝ) (z : Fin n × Wind (b*m) (l+1) → ℝ) :
    treeNum (graftCode b c) r F x z =
      logPool (fun i : Fin b => treeMove c r F x (moveDraw i z)) := by
  unfold treeNum
  rw [pool_tree]
  simp only [treeMove,treeNum,trail_step,moveDraw,Function.comp_def,add_assoc]

theorem tree_fraction [NeZero b] {T : Fin b → P → ℝ}
    (h : ∀ i, lightLog μ (T i)) (e : ∀ i, logCap μ d (T i) B)
    (a : 0 ≤ p) (v : p ≤ d) (u : d ≤ 1) (o : d = 0 → b = 1) :
    logCap μ p (fun z => logPool (fun i => T i z)) (B + Real.log b / d) := by
  apply log_cap_mono (light_pool h) a v
  rcases (a.trans v).eq_or_lt with q|q
  · obtain rfl := o q.symm
    simpa [logPool] using e 0
  exact pool_cap h q u e

theorem tree_num_cap [NeZero m] [NeZero b] (c : LeafCode m) (r : ℕ → ℝ)
    (h : controlledLog C F) {A : ℝ} (g : controlledLog A G)
    (a : 0 ≤ p) (v : p ≤ d) (u : d ≤ 1) (o : d = 0 → b = 1)
    (e : ∀ x : Fin n → ℝ, logCap (white (Fin n × Wind m l)) d
      (treeNum c (shiftSeq r) F x) ((∑ i, G (x i)) + B)) (x : Fin n → ℝ) :
    logCap (white (Fin n × Wind (b*m) (l+1))) p (treeNum (graftCode b c) r F x)
      (((∑ i, massStep d (r 0) G (x i)) + B) + Real.log b / d) := by
  have j := light_move c r h x l
  have y := heat_vec_cap _ (B:=B) g (r 0) x j (fun z => e (fun i => x i + r 0*z i))
  rw [show treeNum (l:=l+1) (graftCode b c) r F x = _ from funext (num_step c r F x)]
  exact tree_fraction (fun i => light_pull (move_law n m l i) j)
    (fun i => cap_pull (move_law n m l i) j y) a v u o

-- REPORTS
end SK
end
end
#check SK.move_inj
#print axioms SK.move_inj
#check SK.move_law
#print axioms SK.move_law
#check SK.num_step
#print axioms SK.num_step
#check SK.tree_fraction
#print axioms SK.tree_fraction
#check SK.tree_num_cap
#print axioms SK.tree_num_cap
