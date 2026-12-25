module
public import IU156Runs
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

/- Theorem 15.6.1, p. 299. Tuple slots are P,Z,Q,Z',W,U,u,v,t.
   Both the exclusion and transport use only the multiplication. -/
variable {S H T X : Type u}

def assocPhi [Mul S] (e : Bool) (x y : Fin 9 → S) : Prop :=
  if e then y 2 * x 7 = y 3 ∧ x 6 * y 4 = x 7 * y 4 ∧ x 7 * y 4 = y 5 * x 8
  else x 0 * y 6 = x 1

def assocPsi [Mul S] (x y z : Fin 9 → S) : Prop :=
  x 0 * z 5 = y 2 * z 5 ∧ x 1 * z 4 ≠ y 3 * z 4

theorem assoc_exclusion (S : Type u) [Semigroup S] :
    IntervalExclusion (assocPhi (S := S)) assocPsi := by
  intro a b c d h₀ h₁ h₂ h₃
  simp only [assocPhi, Bool.false_eq_true, ite_false, ite_true] at h₀ h₁ h₂
  apply h₃.2
  calc
    a 1 * d 4 = a 0 * (b 6 * d 4) := by rw [← h₀, mul_assoc]
    _ = (a 0 * d 5) * b 8 := by rw [h₂.2.1, h₂.2.2, mul_assoc]
    _ = (c 2 * d 5) * b 8 := by rw [h₃.1]
    _ = c 2 * (b 7 * d 4) := by rw [h₂.2.2, mul_assoc]
    _ = c 3 * d 4 := by rw [← mul_assoc, h₁.1]

section Transport
variable [LinearOrder X] {f : X → X → Bool}

theorem assoc_map [Semigroup S] [Semigroup H] {t : X → Fin 9 → S}
    (ht : IntervalRealizes assocPhi assocPsi f t)
    (e : S ↪ H) (he : ∀ x y, e (x * y) = e x * e y) :
    IntervalRealizes assocPhi assocPsi f (fun i j => e (t i j)) := by
  constructor
  · intro i j hij
    simpa only [assocPhi, ← he, e.injective.eq_iff] using ht.1 hij
  · intro i j k hij hjk hz
    simpa only [assocPsi, ← he, ne_eq, e.injective.eq_iff] using ht.2 hij hjk hz

theorem assoc_restrict [Semigroup S] [Semigroup T] {t : X → Fin 9 → T}
    (e : T ↪ S) (he : ∀ x y, e (x * y) = e x * e y)
    (ht : IntervalRealizes assocPhi assocPsi f (fun i j => e (t i j))) :
    IntervalRealizes assocPhi assocPsi f t := by
  constructor
  · intro i j hij
    simpa only [assocPhi, ← he, e.injective.eq_iff] using ht.1 hij
  · intro i j k hij hjk hz
    simpa only [assocPsi, ← he, ne_eq, e.injective.eq_iff] using ht.2 hij hjk hz

end Transport
theorem assoc_realize [LinearOrder X] [SemigroupWithZero S] (f : X → X → Bool)
    (a z b : S) (hne : a * z * b ≠ 0) :
    ∃ t : X → Fin 9 → Run f → S, IntervalRealizes assocPhi assocPsi f t := by
  let u (i : X) (r : Run f) := if r.A i then 0 else z
  let v (i : X) (r : Run f) := if r.C i then z else u i r
  let w (i : X) (r : Run f) := if r.A i then 0 else b
  let p (i : X) (r : Run f) := if i ∈ r.block then a else 0
  let q (i : X) (r : Run f) := if i ∈ r.block then a * z else 0
  let W (i : X) (r : Run f) := if r.top = i then b else 0
  let U (i : X) (r : Run f) := if r.top = i then z else 0
  let t (i : X) : Fin 9 → Run f → S := ![p i,0,p i,q i,W i,U i,u i,v i,w i]
  refine ⟨t, ?_, ?_⟩
  · intro i j hij
    cases h : f i j
    · change p i * u j = 0
      funext r
      by_cases hi : i ∈ r.block
      · have ha : r.A j := ⟨i,hi,hij,h⟩
        simp [p,u,ha]
      · simp [p,hi]
    · change p j * v i = q j ∧ u i * W j = v i * W j ∧ v i * W j = U j * w i
      have hv (r : Run f) (ht : r.top = j) : v i r = u i r := by
        have hw : r.W i := by rw [Run.W,ht]; exact ⟨hij,h⟩
        by_cases hC : r.C i
        · have hA : ¬r.A i := fun hA => run_tasks r i ⟨hA,hC,hw⟩
          simp [v,u,hC,hA]
        · simp [v,hC]
      refine ⟨?_,?_,?_⟩
      · funext r
        by_cases hj : j ∈ r.block
        · have hC : r.C i := ⟨j,hj,hij,h⟩
          simp [p,q,v,hj,hC]
        · simp [p,q,hj]
      · funext r
        by_cases ht : r.top = j
        · simp [hv r ht]
        · simp [W,ht]
      · funext r
        by_cases ht : r.top = j
        · by_cases hA : r.A i <;> simp [hv r ht,u,w,W,U,ht,hA]
        · simp [W,U,ht]
  · intro i j k hij hjk hz
    change p i * U k = p j * U k ∧ (0 : Run f → S) * W k ≠ q j * W k
    constructor
    · funext r
      by_cases ht : r.top = k
      · simp [p,run_same r hij hjk hz ht]
      · simp [U,ht]
    · obtain ⟨r,ht,_,hj⟩ := run_common hij hjk hz
      intro h
      have h' := congrFun h r
      exact hne (by simpa [q,W,ht,hj] using h'.symm)

theorem assoc_lower {c d : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    {I : Type u} (H : I → Type u) [∀ i, Semigroup (H i)]
    (hH : ∀ i, Cardinal.mk (H i) ≤ c)
    (hall : ∀ f : IntervalOrdinal c → IntervalOrdinal c → Bool, ∃ i,
      ∃ t : IntervalOrdinal c → Fin 9 → H i, IntervalRealizes assocPhi assocPsi f t) :
    2 ^ d ≤ Cardinal.mk I :=
  lower_from_patterns hc huc hd hdc hlarge L (fun i => Fin 9 → H i)
    (fun _ => assocPhi) (fun _ => assocPsi)
    (fun i => interval_finite_tuple_card hc.1 (hH i) 9) (fun i => assoc_exclusion (H i)) hall

#print axioms assoc_exclusion
#print axioms assoc_realize
#print axioms assoc_map
#print axioms assoc_restrict
#print axioms assoc_lower
end
end IU.Root.Ch17.JointGroups.Boundary
