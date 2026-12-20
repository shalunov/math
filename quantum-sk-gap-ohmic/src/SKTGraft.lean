module
public import SKTVectorHeat

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def twig (m : ℕ) (i : Fin b) : Fin m ↪ Fin (b*m) where
  toFun j := finProdFinEquiv (i,j)
  inj' := by intro j j' e; exact (Prod.mk.inj (finProdFinEquiv.injective e)).2

def graftCode (b : ℕ) (c : LeafCode m) : LeafCode (b*m) := fun j t =>
  match t with
  | 0 => (finProdFinEquiv.symm j).1.val
  | s+1 => c (finProdFinEquiv.symm j).2 s

theorem graft_prefix (c : LeafCode m) (i i' : Fin b) (j j' : Fin m) (l : ℕ) :
    sameStart (graftCode b c) (twig m i j) (twig m i' j') (l+1) ↔
      i = i' ∧ sameStart c j j' l := by
  constructor
  · intro h
    refine ⟨Fin.ext ?_, fun t ht => ?_⟩
    · simpa [graftCode,twig] using h 0 (Nat.zero_lt_succ _)
    · simpa [graftCode,twig] using h (t+1) (by omega)
  rintro ⟨rfl,h⟩ (_|t) ht
  · simp [graftCode,twig]
  simpa [graftCode,twig] using h t (by omega)

theorem twig_pair (i i' : Fin b) (j j' : Fin m) :
    twig m i j = twig m i' j' ↔ i = i' ∧ j = j' := by
  change finProdFinEquiv (i,j) = finProdFinEquiv (i',j') ↔ _
  simp

theorem graft_cut (c : LeafCode m) (i : Fin b) (j : Fin m) (l : ℕ) :
    leafCut (graftCode b c) (twig m i j) (l+1) = (leafCut c j l).map (twig m i) := by
  ext u
  obtain ⟨⟨i',j'⟩,rfl⟩ := finProdFinEquiv.surjective u
  change twig m i' j' ∈ _ ↔ twig m i' j' ∈ _
  simp only [leafCut, Finset.mem_filter, Finset.mem_univ,true_and, graft_prefix,
    Finset.mem_map,twig_pair]
  aesop

def twigKeys (m : ℕ) (i : Fin b) := Finset.univ.map (twig m i)

theorem graft_first (c : LeafCode m) (i : Fin b) (j : Fin m) :
    leafCut (graftCode b c) (twig m i j) 1 = twigKeys m i := by
  rw [graft_cut,twigKeys]
  simp [leafCut,sameStart]

theorem keys_inj (m b : ℕ) [NeZero m] : Function.Injective (@twigKeys b m) := by
  intro i j e
  have h : twig m i 0 ∈ twigKeys m i := Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  rw [e] at h
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
  exact ((twig_pair _ _ _ _).mp hx).1.symm

def trailSum (c : LeafCode m) (r : ℕ → ℝ) (z : Wind m l → ℝ) (j : Fin m) :=
  ∑ t : Fin l, r t * z (t, leafCut c j (t.val+1))

def shiftSeq (r : ℕ → ℝ) := fun t => r (t+1)

def twigTail (i : Fin b) (e : Wind m l) : Wind (b*m) (l+1) :=
  (e.1.succ, e.2.map (twig m i))

theorem trail_step (c : LeafCode m) (r : ℕ → ℝ) (z : Wind (b*m) (l+1) → ℝ)
    (i : Fin b) (j : Fin m) :
    trailSum (graftCode b c) r z (twig m i j) =
      r 0 * z (0,twigKeys m i) + trailSum c (shiftSeq r) (z ∘ twigTail i) j := by
  simp only [trailSum, Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
  rw [graft_first]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [graft_cut]; rfl

theorem pool_tree [NeZero b] [NeZero m] (x : Fin (b*m) → ℝ) :
    logPool x = logPool (fun i : Fin b => logPool (fun j : Fin m => x (twig m i j))) := by
  rw [pool_flatten,logPool,logPool]
  congr 1
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm

-- REPORTS
end SK
end
end
#check SK.graft_prefix
#print axioms SK.graft_prefix
#check SK.twig_pair
#print axioms SK.twig_pair
#check SK.graft_cut
#print axioms SK.graft_cut
#check SK.graft_first
#print axioms SK.graft_first
#check SK.keys_inj
#print axioms SK.keys_inj
#check SK.trail_step
#print axioms SK.trail_step
#check SK.pool_tree
#print axioms SK.pool_tree
