module
public import IU156SemigroupNegative
public import IU157Glue
public import Mathlib.Algebra.GroupWithZero.Prod

/-! A quotient for semigroups with zero. The normalized coordinates determine
multiplication. The last coordinate records signed multiplicities, so equal
increments cancel and a change in a single coordinate is detectable. -/
@[expose] public section
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive
noncomputable section
namespace SemiGlue

variable {A : Type u} [SemigroupWithZero A]

/-- Collapse the two-sided annihilator to zero. -/
def reduce (x : A) := if ∀ a, x * a = 0 ∧ a * x = 0 then 0 else x

theorem reduce_mul (x y : A) : reduce x * reduce y = x * y := by
  unfold reduce
  split
  · rename_i hx
    rw [zero_mul,(hx y).1]
  · split
    · rename_i hy
      rw [mul_zero,(hy x).2]
    · rfl

theorem reduce_product (h3 : ∀ x y z : A, x * y * z = 0) (x y : A) :
    reduce (x * y) = 0 := by
  apply ite_eq_left
  exact fun a => ⟨h3 x y a, (mul_assoc a x y).symm.trans (h3 a x y)⟩

def code (x : A × A × A) : (A × A × A) × ((A → ℤ) → ℤ) :=
  ((reduce x.1,reduce x.2.1,reduce x.2.2),fun e => e x.1 + e x.2.1 - e x.2.2)

abbrev Q (A : Type u) [SemigroupWithZero A] := Set.range (code (A := A))

def mk (x : A × A × A) : Q A := ⟨code x,x,rfl⟩

theorem surj : Function.Surjective (mk (A := A)) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

instance : Zero (Q A) := ⟨mk 0⟩
instance : Mul (Q A) := ⟨fun x y => mk (x.val.1 * y.val.1)⟩

theorem mk_mul (x y : A × A × A) : mk (x * y) = mk x * mk y := by
  change mk (x * y) = mk ((code x).1 * (code y).1)
  exact congrArg mk (Prod.ext (reduce_mul x.1 y.1).symm
    (Prod.ext (reduce_mul x.2.1 y.2.1).symm (reduce_mul x.2.2 y.2.2).symm))

instance : SemigroupWithZero (Q A) where
  mul_assoc := by
    intro a b c
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    obtain ⟨z,rfl⟩ := surj c
    simp only [← mk_mul,mul_assoc]
  mul_zero := by
    intro a
    obtain ⟨x,rfl⟩ := surj a
    change mk x * mk 0 = mk 0
    rw [← mk_mul,mul_zero]
  zero_mul := by
    intro a
    obtain ⟨x,rfl⟩ := surj a
    change mk 0 * mk x = mk 0
    rw [← mk_mul,zero_mul]

theorem models_prod {E : Set (Word × Word)} {B : Type u} [SemigroupWithZero B]
    (hA : Models E A) (hB : Models E B) : Models E (A × B) := by
  intro e he v
  have hp {S : Type u} [SemigroupWithZero S] (m : A × B → S) (hz : m 0 = 0)
      (hm : ∀ x y, m (x*y) = m x * m y) (hs : Models E S) :
      m (e.1.eval v) = m (e.2.eval v) := by
    rw [Word.map_eval m hz hm,Word.map_eval m hz hm]
    exact hs e he _
  exact Prod.ext (hp Prod.fst rfl (fun _ _ => rfl) hA) (hp Prod.snd rfl (fun _ _ => rfl) hB)

theorem models {E : Set (Word × Word)} (h : Models E A) : Models E (Q A) := by
  intro e he v
  choose w hw using fun i => surj (v i)
  have hv : v = mk ∘ w := (funext hw).symm
  rw [hv,← Word.map_eval mk rfl mk_mul,← Word.map_eval mk rfl mk_mul]
  exact congrArg mk (models_prod h (models_prod h h) e he w)

def rect (x y z w : A) : Prop :=
  (reduce x = reduce z ∧ reduce y = reduce w) ∨
  (reduce x = reduce y ∧ reduce z = reduce w)

theorem rect_cancel {x y z w t : A} (h : rect x y z w) (k : rect t y z w) :
    reduce x = reduce t := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases k with ⟨k₁,k₂⟩ | ⟨k₁,k₂⟩
  · exact h₁.trans k₁.symm
  · exact (h₁.trans k₂).trans (k₁.trans h₂).symm
  · exact (h₁.trans k₂).trans (k₁.trans h₂).symm
  · exact h₁.trans k₁.symm

omit [SemigroupWithZero A] in
theorem detect {x t : A} (h : ∀ e : A → ℤ, e x = e t) : x = t := by
  by_contra ht
  simpa [Ne.symm ht] using h (fun z => if z = x then 1 else 0)

theorem patch : Patch (rect (A := A)) (fun x y z => mk (x,y,z)) where
  diag := fun _ _ => .inl ⟨rfl,rfl⟩
  parallel := fun _ _ => .inr ⟨rfl,rfl⟩
  cancel := by
    intro x y z w t a h k
    have he := rect_cancel h k
    constructor
    · apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change (reduce x,reduce a,reduce x) = (reduce t,reduce a,reduce t)
        rw [he]
      · funext e
        change e x + e a - e x = e t + e a - e t
        simp
    · apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change (reduce a,reduce x,reduce x) = (reduce a,reduce t,reduce t)
        rw [he]
      · funext e
        change e a + e x - e x = e a + e t - e t
        simp
  separate := by
    intro x t a b
    constructor
    · intro h
      apply detect
      intro e
      have he : e x + e a - e a = e t + e b - e b :=
        congrArg (fun q : Q A => q.val.2 e) h
      simpa using he
    · intro h
      apply detect
      intro e
      have he : e a + e x - e a = e b + e t - e b :=
        congrArg (fun q : Q A => q.val.2 e) h
      simpa using he

end SemiGlue

open SemiGlue in
theorem semi_patch {E : Set (Word × Word)} {A : Type u} [SemigroupWithZero A]
    (h : Models E A) (h3 : ∀ x y z : A, x*y*z = 0) :
    ∃ (B : Type u) (_ : SemigroupWithZero B) (R : A → A → A → A → Prop) (q : A → A → A → B),
      Models E (B × B) ∧ Patch R q ∧
      (∀ x y z w x' y' z' w', R x y z w → R x' y' z' w' →
        R (x*x') (y*y') (z*z') (w*w')) ∧ q 0 0 0 = 0 ∧
      ∀ x y z x' y' z', q (x*x') (y*y') (z*z') = q x y z * q x' y' z' := by
  refine ⟨Q A,inferInstance,rect,fun x y z => mk (x,y,z),models_prod (models h) (models h),
    patch,?_,rfl,fun x y z a b c => mk_mul (x,y,z) (a,b,c)⟩
  intro x y z w a b c d _ _
  exact .inl ⟨(reduce_product h3 x a).trans (reduce_product h3 z c).symm,
    (reduce_product h3 y b).trans (reduce_product h3 w d).symm⟩

#print axioms semi_patch
end
end IU.Root.Ch17.JointGroups.Boundary.Olive
