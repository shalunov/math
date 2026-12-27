import IU1077ChamberTypes
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup

/-- A path with a chosen incident chamber at each end. A change
multiplies a chamber label on the right by an element of the vertex
group without moving the vertex. Only the two crossing constructors
traverse edges. -/
inductive Route : V → V → Type
  | stay (v : V) : Route v v
  | change (v : V) (g : v.K) : Route v v
  | go (e : Edge) : Route e.src e.dst
  | back (e : Edge) : Route e.dst e.src
  | join {u v w} : Route u v → Route v w → Route u w

namespace Route
infixr:65 " ⬝ " => Route.join

def weight : {u v : V} → Route u v → E
  | _,_, .stay _ | _,_, .go _ | _,_, .back _ => 1
  | _,_, .change _ g => g.val
  | _,_, .join p q => weight p * weight q

def rev : {u v : V} → Route u v → Route v u
  | _,_, .stay v => .stay v
  | _,_, .go e => .back e
  | _,_, .back e => .go e
  | _,_, .change v g => .change v g⁻¹
  | _,_, .join p q => .join (rev q) (rev p)

/-- The only geometric reductions are reversal and the triangular
face move. The last rule changes the representative of a single edge. -/
inductive Hom : {u v : V} → Route u v → Route u v → Prop
  | refl {u v} (p : Route u v) : Hom p p
  | symm {u v} {p q : Route u v} : Hom p q → Hom q p
  | trans {u v} {p q r : Route u v} : Hom p q → Hom q r → Hom p r
  | comp {u v w} {p q : Route u v} {s t : Route v w} :
      Hom p q → Hom s t → Hom (p ⬝ s) (q ⬝ t)
  | assoc {u v w z} (p : Route u v) (q : Route v w) (r : Route w z) :
      Hom ((p ⬝ q) ⬝ r) (p ⬝ q ⬝ r)
  | left {u v} (p : Route u v) : Hom (stay u ⬝ p) p
  | right {u v} (p : Route u v) : Hom (p ⬝ stay v) p
  | identity (v) : Hom (change v 1) (stay v)
  | product (v) (g h : v.K) : Hom (change v g ⬝ change v h) (change v (g*h))
  | out (e) : Hom (go e ⬝ back e) (stay e.src)
  | ret (e) : Hom (back e ⬝ go e) (stay e.dst)
  | triangle (i) : Hom (go .ab ⬝ go (.bc i)) (go (.ac i))
  | slide (e : Edge) (g : e.K) :
      Hom (change e.src (e.startInc g) ⬝ go e) (go e ⬝ change e.dst (e.endInc g))

variable {u v w z : V}

theorem Hom.weight_eq {p q : Route u v} (h : Hom p q) : weight p = weight q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | comp _ _ a b => exact congrArg₂ (· * ·) a b
  | assoc => exact mul_assoc _ _ _
  | left => exact one_mul _
  | right => exact mul_one _
  | identity | product => rfl
  | out | ret | triangle => exact one_mul _
  | slide e g => exact (mul_one g.val).trans (one_mul g.val).symm

theorem right_rev (p : Route u v) : Hom (p ⬝ rev p) (stay u) := by
  induction p with
  | stay v => exact .left _
  | go e => exact .out _
  | back e => exact .ret _
  | change v g =>
    change Hom (change v g ⬝ change v g⁻¹) _
    apply Hom.trans (.product _ _ _)
    rw [mul_inv_cancel]
    exact .identity _
  | join p q ip iq =>
    apply Hom.trans (.assoc p q _)
    apply Hom.trans (.comp (.refl _) (.trans (Hom.assoc _ _ _).symm (.comp iq (.refl _))))
    exact .trans (.comp (.refl _) (.left _)) ip

theorem rev_rev (p : Route u v) : rev (rev p) = p := by
  induction p <;> simp_all only [rev,inv_inv]

theorem left_rev (p : Route u v) : Hom (rev p ⬝ p) (stay v) := by
  simpa only [rev_rev] using right_rev (rev p)

def ht (u v : V) : Setoid (Route u v) :=
  ⟨Hom,fun p => .refl p,fun h => .symm h,fun a b => .trans a b⟩

abbrev Ar (u v : V) := Quotient (ht u v)
def cls (p : Route u v) : Ar u v := Quotient.mk _ p
def unit (u) : Ar u u := cls (stay u)
def cat : Ar u v → Ar v w → Ar u w :=
  Quotient.map₂ join (fun _ _ hp _ _ hq => Hom.comp hp hq)

theorem cls_eq {p q : Route u v} : cls p = cls q ↔ Hom p q :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := ht u v) h⟩

theorem cat_assoc (a : Ar u v) (b : Ar v w) (c : Ar w z) :
    cat (cat a b) c = cat a (cat b c) := by
  induction a,b,c using Quotient.inductionOn₃ with
  | _ x y z => exact cls_eq.mpr (.assoc x y z)

@[simp] theorem unit_cat (a : Ar u v) : cat (unit u) a = a := by
  induction a using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (.left p)

@[simp] theorem cat_unit (a : Ar u v) : cat a (unit v) = a := by
  induction a using Quotient.inductionOn with
  | _ p => exact cls_eq.mpr (.right p)

@[simp] theorem cat_rev (p : Route u v) : cat (cls p) (cls (rev p)) = unit u :=
  cls_eq.mpr (right_rev p)
@[simp] theorem rev_cat (p : Route u v) : cat (cls (rev p)) (cls p) = unit v :=
  cls_eq.mpr (left_rev p)

instance based (u : V) : Group (Ar u u) where
  one := unit u
  mul := cat
  inv p := cls (rev p.out)
  one_mul := unit_cat
  mul_one := cat_unit
  mul_assoc := cat_assoc
  inv_mul_cancel p := by
    have h := rev_cat p.out
    have hp : cls p.out = p := Quotient.out_eq _
    rw [hp] at h
    exact h

end Route

end
end IU1077.Cap.Development
