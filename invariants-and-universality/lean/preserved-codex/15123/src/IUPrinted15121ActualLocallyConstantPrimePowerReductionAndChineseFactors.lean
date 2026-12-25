import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Data.Nat.Factorization.Basic

open Set

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v w
noncomputable section

/-- The true residue reduction modulo p on the given prime-power
coefficient ring; no arbitrary division or choice of basis here. -/
def primePowerReduce {p a : ℕ} (ha : 0 < a) : ZMod (p ^ a) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt ha)) (ZMod p)

theorem primePowerReduce_val {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (x : ZMod (p ^ a)) :
    primePowerReduce ha x = (x.val : ZMod p) := by
  let _ : NeZero (p ^ a) := ⟨(pow_pos hp a).ne'⟩
  exact ZMod.cast_eq_val x

theorem primePowerReduce_surjective {p a : ℕ} (hp : 0 < p) (ha : 0 < a) :
    Function.Surjective (primePowerReduce (p := p) ha) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  intro y
  refine ⟨(y.val : ZMod (p ^ a)),?_⟩
  exact (map_natCast (primePowerReduce (p := p) ha) y.val).trans (ZMod.natCast_zmod_val y)

theorem primePowerReduce_eq_zero_iff {p a : ℕ} (hp : 0 < p) (ha : 0 < a) (x : ZMod (p ^ a)) :
    primePowerReduce ha x = 0 ↔ ∃ y : ZMod (p ^ a), x = (p : ZMod (p ^ a)) * y := by
  let _ : NeZero (p ^ a) := ⟨(pow_pos hp a).ne'⟩
  constructor
  · intro hx
    have hdiv : p ∣ x.val := (ZMod.natCast_eq_zero_iff _ _).1 ((primePowerReduce_val hp ha x).symm.trans hx)
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨(k : ZMod (p ^ a)),?_⟩
    exact (ZMod.natCast_zmod_val x).symm.trans
      ((congrArg (fun n : ℕ => (n : ZMod (p ^ a))) hk).trans (Nat.cast_mul p k))
  · rintro ⟨y,hy⟩
    rw [hy,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

/-- Exact lower-layer scalar cancellation used to recognize the
residue after multiplication by p^j, j strictly below the exponent. -/
theorem reduction_zero_of_prime_layer_annihilation {p a j : ℕ} (hp : 0 < p) (hj : j < a)
    (x : ZMod (p ^ a)) (h : (p : ZMod (p ^ a)) ^ j * x = 0) :
    primePowerReduce (Nat.zero_lt_of_lt hj) x = 0 := by
  let _ : NeZero (p ^ a) := ⟨(pow_pos hp a).ne'⟩
  have hc : ((p ^ j * x.val : ℕ) : ZMod (p ^ a)) = 0 := by
    rw [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] <;> exact h
  have hdiv : p ^ a ∣ p ^ j * x.val := (ZMod.natCast_eq_zero_iff _ _).1 hc
  have hs : p ^ a = p ^ j * p ^ (a - j) := by
    rw [← pow_add,Nat.add_sub_of_le hj.le]
  rw (occs := .pos [1]) [hs] at hdiv
  have hval := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp j) hdiv
  have hdiv' : p ∣ x.val := (dvd_pow_self p (Nat.ne_of_gt (Nat.sub_pos_of_lt hj))).trans hval
  exact (primePowerReduce_val hp (Nat.zero_lt_of_lt hj) x).trans
    ((ZMod.natCast_eq_zero_iff _ _).2 hdiv')

variable {X : Type u} [TopologicalSpace X]

/-- The same ring reduction on actual locally constant functions.
Both lifting and dividing below stay in this function space. -/
def lcReduce {p a : ℕ} (ha : 0 < a) :
    LocallyConstant X (ZMod (p ^ a)) →+* LocallyConstant X (ZMod p) where
  toFun f := f.map (primePowerReduce ha)
  map_zero' := LocallyConstant.ext (fun _ => map_zero (primePowerReduce (p := p) ha))
  map_one' := LocallyConstant.ext (fun _ => map_one (primePowerReduce (p := p) ha))
  map_add' f g := LocallyConstant.ext (fun x => map_add (primePowerReduce ha) (f x) (g x))
  map_mul' f g := LocallyConstant.ext (fun x => map_mul (primePowerReduce ha) (f x) (g x))

theorem lcReduce_surjective {p a : ℕ} (hp : 0 < p) (ha : 0 < a) :
    Function.Surjective (lcReduce (X := X) (p := p) ha) := by
  intro f
  let lift : ZMod p → ZMod (p ^ a) := fun y => Classical.choose (primePowerReduce_surjective hp ha y)
  exact ⟨f.map lift,LocallyConstant.ext (fun x =>
    Classical.choose_spec (primePowerReduce_surjective hp ha (f x)))⟩

theorem lcReduce_eq_zero_iff {p a : ℕ} (hp : 0 < p) (ha : 0 < a)
    (f : LocallyConstant X (ZMod (p ^ a))) :
    lcReduce ha f = 0 ↔ ∃ g : LocallyConstant X (ZMod (p ^ a)), f = (p : ZMod (p ^ a)) • g := by
  constructor
  · intro h
    let cut (x : ZMod (p ^ a)) : ZMod (p ^ a) :=
      if e : primePowerReduce ha x = 0 then Classical.choose ((primePowerReduce_eq_zero_iff hp ha x).1 e)
      else 0
    refine ⟨f.map cut,LocallyConstant.ext (fun x => ?_)⟩
    have hx : primePowerReduce ha (f x) = 0 :=
      congrArg (fun g : LocallyConstant X (ZMod p) => g x) h
    change f x = (p : ZMod (p ^ a)) * cut (f x)
    rw [show cut (f x) = Classical.choose ((primePowerReduce_eq_zero_iff hp ha (f x)).1 hx) from dite_eq_left hx]
    exact Classical.choose_spec ((primePowerReduce_eq_zero_iff hp ha (f x)).1 hx)
  · rintro ⟨g,rfl⟩
    apply LocallyConstant.ext
    intro x
    change primePowerReduce ha ((p : ZMod (p ^ a)) * g x) = 0
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem lcReduce_zero_of_prime_layer_annihilation {p a j : ℕ} (hp : 0 < p) (hj : j < a)
    (f : LocallyConstant X (ZMod (p ^ a))) (h : (p : ZMod (p ^ a)) ^ j • f = 0) :
    lcReduce (Nat.zero_lt_of_lt hj) f = 0 := by
  apply LocallyConstant.ext
  intro x
  exact reduction_zero_of_prime_layer_annihilation hp hj (f x)
    (congrArg (fun g : LocallyConstant X (ZMod (p ^ a)) => g x) h)

/-- Dependent finite product of functions over the same Stone space.
Local constancy uses the finite intersection of their actual open
level cells. -/
def assembleFinite {I : Type v} [Finite I] {D : I → Type w}
    (f : ∀ i, LocallyConstant X (D i)) : LocallyConstant X (∀ i, D i) := by
  refine ⟨fun x i => f i x, (IsLocallyConstant.iff_exists_open _).2 fun x => ?_⟩
  classical
  choose U hU hx hread using fun i =>
    (IsLocallyConstant.iff_exists_open (f i)).1 (f i).isLocallyConstant x
  exact ⟨⋂ i, U i,isOpen_iInter_of_finite hU,Set.mem_iInter.2 hx,fun y hy =>
    funext (fun i => hread i y (Set.mem_iInter.1 hy i))⟩

/-- The literal Chinese-remainder factors, all at the same point.
The ring equivalence takes the single constant 1 to all constants 1. -/
def lcChineseRemainder {e : ℕ} (he : e ≠ 0) :
    LocallyConstant X (ZMod e) ≃+*
      (∀ i : e.primeFactors, LocallyConstant X (ZMod ((i : ℕ) ^ e.factorization i))) where
  toFun f i := f.map (fun a => ZMod.equivPi e he a i)
  invFun f := (assembleFinite f).map (ZMod.equivPi e he).symm
  left_inv f := LocallyConstant.ext (fun x => (ZMod.equivPi e he).symm_apply_apply (f x))
  right_inv f := by
    funext i
    exact LocallyConstant.ext (fun x =>
      congrFun ((ZMod.equivPi e he).apply_symm_apply (fun j => f j x)) i)
  map_mul' f g := by
    funext i
    exact LocallyConstant.ext (fun x => congrFun (map_mul (ZMod.equivPi e he) (f x) (g x)) i)
  map_add' f g := by
    funext i
    exact LocallyConstant.ext (fun x => congrFun (map_add (ZMod.equivPi e he) (f x) (g x)) i)

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.lcReduce_eq_zero_iff
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.lcReduce_zero_of_prime_layer_annihilation
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.lcChineseRemainder
