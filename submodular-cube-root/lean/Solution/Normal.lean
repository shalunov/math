import Solution.Clip
open Finset
namespace Cube.Fit.Norm
variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
def scal (t : I → ℚ) := univ.image t
abbrev S (t : I → ℚ) := ↥(scal t)
def atRow (t : I → ℚ) (j : I) : S t :=
  ⟨t j, mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
abbrev X (V : Type) (t : I → ℚ) := (S t × V) ⊕ (I × V) ⊕ (S t × I × I)
def keep (V : Type) [Fintype V] (v : I → ℚ) (s : ℚ) (b c : I) :=
  decide (s ≤ 1000*(Fintype.card V:ℚ)*v b ∧ s ≤ 1000*(Fintype.card V:ℚ)*v c)
variable {t : I → ℚ}
def D {R : Type} (x : X V t → R) (s : S t) (i : V) := x (.inl (s,i))
def Y {R : Type} [Zero R] (A : I → Finset V) (x : X V t → R) (j : I) (i : V) :=
  if i ∈ A j then x (.inr (.inl (j,i))) else 0
def C {R : Type} [Zero R] (v : I → ℚ) (x : X V t → R) (s : S t) (b c : I) :=
  if keep V v s.val b c then x (.inr (.inr (s,b,c))) else 0

structure Valid (A : I → Finset V) (v t q : I → ℚ) (x : X V t → ℝ) (ε : ℝ) : Prop where
  bound : ∀ j i, Y A x j i - D x (atRow t j) i ≤ 0 + ε
  low : ∀ j, -(∑ i, Y A x j i) ≤ -((v j:ℝ)/7/(t j:ℝ)) + ε
  high : ∀ j, (∑ i, Y A x j i) ≤ 1 + ε
  rows : ∀ j b, (∑ i ∈ A b, Y A x j i) ≤ (v b:ℝ)/(t j:ℝ) + ε
  pair : ∀ s : S t, ∀ b c, ∀ i ∈ A b ∩ A c, D x s i - C v x s b c ≤ 0 + ε
  budget : (∑ s : S t, ∑ b, ∑ c, (s.val:ℝ)^2 * (q b:ℝ) * (q c:ℝ) * C v x s b c) ≤ 1 + ε

def precision (V : Type) [Fintype V] := 1000*(Fintype.card V+1)
def deltaOut (x : X V t → ℚ) (s : ℚ) (i : V) :=
  if hs : s ∈ scal t then max (s * D x ⟨s,hs⟩ i - (1/(precision V:ℚ))*s) 0 else 0
def yOut (A : I → Finset V) (x : X V t → ℚ) (j : I) (i : V) :=
  max (t j * Y A x j i - 2*((1/(precision V:ℚ))*t j)) 0

def unitVec {U : Type} [DecidableEq U] (k : U) (l : U) : ℚ := if k = l then 1 else 0
def boundF [DecidableEq I] (A : I → Finset V) (t : I → ℚ) (j : I) (i : V) : Descent.Facet (X V t) :=
  ⟨fun l => Y A (unitVec l) j i - D (unitVec l) (atRow t j) i, 0⟩
def lowF [DecidableEq I] (A : I → Finset V) (v t : I → ℚ) (j : I) : Descent.Facet (X V t) :=
  ⟨fun l => -(∑ i, Y A (unitVec l) j i), -(v j / 7 / t j)⟩
def highF [DecidableEq I] (A : I → Finset V) (t : I → ℚ) (j : I) : Descent.Facet (X V t) :=
  ⟨fun l => ∑ i, Y A (unitVec l) j i, 1⟩
def rowF [DecidableEq I] (A : I → Finset V) (v t : I → ℚ) (j b : I) : Descent.Facet (X V t) :=
  ⟨fun l => ∑ i ∈ A b, Y A (unitVec l) j i, v b / t j⟩
def pairF [DecidableEq I] (v : I → ℚ) (s : S t) (b c : I) (i : V) : Descent.Facet (X V t) :=
  ⟨fun l => D (unitVec l) s i - C v (unitVec l) s b c, 0⟩
def budgetF [DecidableEq I] (V : Type) [Fintype V] [DecidableEq V] (v t q : I → ℚ) : Descent.Facet (X V t) :=
  ⟨fun l => ∑ s : S t, ∑ b, ∑ c, s.val^2 * q b * q c * C v (unitVec l) s b c, 1⟩
def facets [DecidableEq I] (vs : List V) (js : List I) (A : I → Finset V) (v t q : I → ℚ) :=
  budgetF V v t q ::
   ((js.flatMap fun j =>
      lowF A v t j :: highF A t j :: (vs.map (boundF A t j) ++ js.map (rowF A v t j))) ++
    (js.flatMap fun j => js.flatMap fun b => js.flatMap fun c =>
      (vs.filter fun i => decide (i ∈ A b ∩ A c)).map (pairF v (atRow t j) b c)))
end Cube.Fit.Norm
