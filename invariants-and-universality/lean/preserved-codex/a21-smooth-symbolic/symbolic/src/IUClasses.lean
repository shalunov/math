import IUTail

/-! Central equality at birth and its product extension. Replace each base
block by the canonical representative in *its own language*. This operation
respects the two different concatenations, including all spacers. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Symbolic.Rule
open Decoration

variable (e : Tolerances) (T : Trees)

def middle (n : ℕ) (i : Position e n) :=
  let k := length e n
  let J := stripes e n
  let d := k/(2 * margin (n+1) * J)
  d ≤ i.val % (k/J) ∧ i.val % (k/J) < k/J - d

def child (n : ℕ) (j : Row e (n+1)) := old e n (cut (bits T) (n+1)) j

def central (n : ℕ) : Setoid (Row e (n+1)) where
  r j k := ∀ i, middle e n i → child e T n j i = child e T n k i
  iseqv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h h' i hi => (h i hi).trans (h' i hi)⟩

variable (r : ℕ) (Q : Setoid (Row e r))

def productClass : (m : ℕ) → Row e (r+m) → Row e (r+m) → Prop
  | 0,j,k => Q.r j k
  | m+1,j,k => ∀ i, productClass m (child e T (r+m) j i) (child e T (r+m) k i)

def representative (j : Row e r) := (Quotient.mk Q j).out

theorem repr_eq (j k : Row e r) :
    representative e r Q j = representative e r Q k ↔ Q.r j k := by
  refine ⟨fun h => Quotient.exact ?_,fun h => congrArg Quotient.out (Quotient.sound h)⟩
  exact (Quotient.out_eq (Quotient.mk Q j)).symm.trans
    ((congrArg (Quotient.mk Q) h).trans (Quotient.out_eq (Quotient.mk Q k)))

def normalized (b : Bool) : (m : ℕ) → Row e (r+m) → List Letter
  | 0,j => selected e b r T (representative e r Q j)
  | m+1,j => join e b (r+m) fun i => normalized b m (child e T (r+m) j i)

theorem normal_length (b : Bool) (m : ℕ) (j : Row e (r+m)) :
    (normalized e T r Q b m j).length = heightWord e b (r+m) := by
  induction m with
  | zero => exact name_length e b r _ _
  | succ m ih =>
    rw [normalized,← Nat.add_assoc,heightWord]
    cases b with
    | false => exact cat_length fun i => ih _
    | true =>
      have h : ∀ i, (normalized e T r Q true m (child e T (r+m) j i)).length =
          (angle e (r+m)).q := fun i => (ih _).trans (real_length e (r+m))
      exact (twist_length (n := r+m) (a := angle e (r+m)) (c := columns e (r+m))
        (ell_two (r+m) e) h).trans (denom e (r+m)).symm

theorem normal_iff (b : Bool) (m : ℕ) (j k : Row e (r+m)) :
    normalized e T r Q b m j = normalized e T r Q b m k ↔ productClass e T r Q m j k := by
  induction m with
  | zero =>
    rw [normalized,normalized,selected_injective,productClass,repr_eq]
    simp
  | succ m ih =>
    rw [normalized,normalized,productClass]
    constructor
    · intro he i
      have h := join_inj e b (r+m)
        (fun i => normal_length e T r Q b m (child e T (r+m) j i))
        (fun i => normal_length e T r Q b m (child e T (r+m) k i)) he
      exact (ih _ _).mp (congrFun h i)
    · exact fun h => congrArg (join e b (r+m)) (funext fun i => (ih _ _).mpr (h i))

def classes (b : Bool) (m : ℕ) : Setoid (Row e (r+m)) :=
  Setoid.ker (normalized e T r Q b m)

theorem transfer (m : ℕ) :
    classes e T r Q false m = classes e T r Q true m := by
  apply Setoid.ext
  intro j k
  exact (normal_iff e T r Q false m j k).trans (normal_iff e T r Q true m j k).symm

theorem refinement (P : Setoid (Row e r)) (h : ∀ j k, P.r j k → Q.r j k)
    (m : ℕ) (j k : Row e (r+m)) :
    productClass e T r P m j k → productClass e T r Q m j k := by
  induction m with
  | zero => exact h j k
  | succ m ih =>
    rw [productClass,productClass]
    exact fun he i => ih _ _ (he i)

end ToralAbC.Symbolic.Rule
