module
public import Target

@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI
variable {n k r : ℕ}

/-- The exact goal on a fixed member of the family. -/
def Hit (V : Set (Point n)) := ∃ x : Vec n, graph x ∈ V
def Small (V : Set (Point n)) := ¬ AtLeast V Prod.fst 3
def FoldCase := ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n),
  Hyp V → Fold V → Small V → Hit V

/-- 111–124. Only containment, the hypotheses and dimension n are needed. -/
def Slice := ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n), Hyp V → Small V →
  ∃ W ⊆ V, Hyp W ∧ Fold W

/-- Alternative to Bertini. Destroy a single dominant (n+1)-tuple. -/
def Cut := ∀ (n : ℕ), 0 < n → ∀ V : Set (Point n), Hyp V → Small V →
  ∀ u : Fin (n+1) ↪ Coord n, Dominant V (fun p j => coords p (u j)) →
  ∃ W ⊆ V, Hyp W ∧ ¬ Dominant W (fun p j => coords p (u j))

/-- 718–775. Only equality projections at dimension two. -/
def Surface (V : Set (Point n)) := Hyp V ∧ Fold V ∧ AddDim V 2
def Low (V : Set (Point n)) := ∀ k, ∀ A : Rows k n, ¬ Full V A
def Minimal (V : Set (Point n)) (A : Rows k n) :=
  Full V A ∧ ∀ r, r < k → ∀ B : Rows r n, ¬ Full V B
def Maximal (V : Set (Point n)) (A : Rows k n) :=
  Tight V A ∧ ∀ r, k < r → ∀ B : Rows r n, ¬ Tight V B

def Saturation := ∀ {n} {V : Set (Point n)}, Surface V → ¬ Strict V →
  ∃ k, ∃ A : Rows k n, Tight V A
def RankStep := ∀ {n k} {V : Set (Point n)} {A : Rows k n},
  Surface V → Low V → Maximal V A →
    AddDim (imageClosure V A) 1 ∧ AtLeast V (joint A) (k+1) ∧
    ¬ AtLeast V (joint A) (k+2)
def ProjectionBound := ∀ {n k} {V : Set (Point n)} {A : Rows k n},
  Surface V → Minimal V A → Small (imageClosure V A)
def FullTransfer := ∀ {n k r} {V : Set (Point n)} {A : Rows k n} {B : Rows r k},
  Surface V → Minimal V A → AddDim (imageClosure V A) 2 →
  Full (imageClosure V A) B → Full V (B*A)
def ProductOpen := ∀ {n k} {V : Set (Point n)} {A : Rows k n},
  Surface V → Minimal V A → Cylinder V A

/-- A point at which the unused torus entries really are arbitrary. -/
def Liftable (V : Set (Point n)) (A : Rows k n) (p : Point k) :=
  ∃ x, addMap A x = p.1 ∧ ∀ y, Torus y → monMap A y = p.2 → (x,y) ∈ V

/-- Only two tasks occur. The second keeps the particular original
variety and its minimal full projection. No arbitrary exclusion parameter. -/
inductive Request : {k : ℕ} → Set (Point k) → (Point k → Prop) → Prop
  | root {k : ℕ} (W : Set (Point k)) : Request W (fun _ => True)
  | parent {n k : ℕ} {V : Set (Point n)} {A : Rows k n} (s : Surface V)
      (m : Minimal V A) (c : Cylinder V A) :
      Request (imageClosure V A) (Liftable V A)

def Served (V : Set (Point n)) (R : Point n → Prop) :=
  ∃ x : Vec n, graph x ∈ V ∧ R (graph x)

/-- Terminal existence obligations of the printed argument.
These are unproved propositions, never declarations of facts. -/
def CurveExistence := ∀ {n} {V : Set (Point n)} {R}, 0 < n →
  Hyp V → Fold V → AddDim V 1 → Request V R → Served V R
def RelativeExistence := ∀ {n k} {V : Set (Point n)} {R} {A : Rows k n},
  Surface V → Low V → Maximal V A → Request V R →
  Hyp (imageClosure V A) → Fold (imageClosure V A) → AddDim (imageClosure V A) 1 →
  AtLeast V (joint A) (k+1) → ¬ AtLeast V (joint A) (k+2) → Served V R
def StrictExistence := ∀ {n} {V : Set (Point n)} {R}, 0 < n →
  Surface V → Strict V → Request V R → Served V R

/-- Existence-only use of the two-scale local mass assertion. -/
def CountPatch (V : Set (Point n)) (R : Point n → Prop)
    (x : ℝ → Vec 2 → Vec n) (O : Set (Vec 2)) (a b : ℕ) :=
  ∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
    ∃ (N : ℕ) (w : Fin N → Vec 2),
      (∀ i, w i ∈ O ∧ graph (x t (w i)) ∈ V) ∧
      c ≤ t^(a+b) * (N : ℝ) ∧
      ∀ I : Finset (Fin N), (∀ i ∈ I, ¬R (graph (x t (w i)))) →
        t^(a+b) * (I.card : ℝ) < c

end EAC.ResultI
end
