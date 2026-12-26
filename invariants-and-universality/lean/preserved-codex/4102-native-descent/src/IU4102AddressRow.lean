import IU4102Bounds
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- A raw successor binary row selects the internally supplied subset S of
predecessor roster indices. The result is the set of their evaluated
values; no active vertex, nonempty edge set or injective roster is required. -/
def RowValues (C E j S f Z : V) : Prop :=
  ∀ z, z ∈ Z ↔ ∃ k x, k ∈ S ∧ val f k x ∧ RankRead C E j x z

def selectedValueF (C E j f k z : Nat) : F :=
  ex (both (valF (f+1) (k+1) 0) (rankReadF (C+1) (E+1) (j+1) 0 (z+1)))

theorem selectedValueS (s : Nat → V) (C E j f k z : Nat) :
    sat (selectedValueF C E j f k z) s ↔
      ∃ x, val (s f) (s k) x ∧ RankRead (s C) (s E) (s j) x (s z) := by
  simp only [selectedValueF,exS,andS,valS,rankReadS,push]

theorem rowValuesExists (H : ZF V) {C E j w S f : V}
    (rj : internal (row C j)) (gf : graph f (el w) (row C j)) (sS : sub S w) :
    ∃ Z, ∀ T, RowValues C E j S f T ↔ T = Z := by
  obtain ⟨q,_,eq⟩ := makeGraph (A := el S) (B := fun _ => True) H
    ⟨S,fun _ => Iff.rfl⟩ (fun k z => ∃ x, val f k x ∧ RankRead C E j x z)
    (ex (both (pairF 1 2 0) (selectedValueF 3 4 5 6 2 0)))
    (push C (push E (push j fun _ => f)))
    (by intros; simp only [exS,andS,pairS,selectedValueS,push])
    (fun _ _ _ _ => trivial) (by
      intro k hk
      obtain ⟨x,hx⟩ := total gf (sS k hk)
      obtain ⟨U,e⟩ := rankReadExists H (E := E) rj (typed gf hx).2
      refine ⟨U,fun T => ⟨?_,?_⟩⟩
      · rintro ⟨y,hy,hT⟩
        exact (e T).mp ((unique gf hy hx) ▸ hT)
      · intro h
        exact ⟨x,hx,(e T).mpr h⟩)
  obtain ⟨Z,hZ⟩ := rangeSetExists H q
  have valueEq (k z : V) : val q k z ↔ ∃ x, k ∈ S ∧ val f k x ∧ RankRead C E j x z :=
    (eq k z).trans ⟨fun ⟨h,x,v,r⟩ => ⟨x,h,v,r⟩,fun ⟨x,h,v,r⟩ => ⟨h,x,v,r⟩⟩
  have link (T : V) : RangeSet q T ↔ RowValues C E j S f T :=
    ⟨fun t z => (t z).trans (exists_congr fun k => valueEq k z),
     fun t z => (t z).trans (exists_congr fun k => (valueEq k z).symm)⟩
  exact ⟨Z,fun T => (link T).symm.trans (hZ T)⟩

def SelectedMatch (E j S T f g : V) : Prop :=
  ∀ k x, k ∈ S → val f k x → ∃ l y, l ∈ T ∧ val g l y ∧ rel E j x y

/-- Matching ordinary predecessor rows is valid in both directions,
including a repeated value on distinct positions and an empty bit row. -/
theorem selectedValuesExact (H : ZF V) {w a L C E Q j S T f g U Z : V}
    (tower' : tower w a L C E Q) (lad : ladder w a L) (oa : ord a) (ja : le j a)
    (gf : graph f (el w) (row C j)) (gg : graph g (el w) (row C j))
    (hU : RowValues C E j S f U) (hZ : RowValues C E j T g Z) :
    U = Z ↔ SelectedMatch E j S T f g ∧ SelectedMatch E j T S g f := by
  have rj := rowSet tower'.1 ja
  have m {f' g' S' T' U' Z' : V}
      (gf' : graph f' (el w) (row C j)) (gg' : graph g' (el w) (row C j))
      (hu : RowValues C E j S' f' U') (hz : RowValues C E j T' g' Z') :
      sub U' Z' ↔ SelectedMatch E j S' T' f' g' := by
    constructor
    · intro inc k x hk hx
      obtain ⟨v,vv⟩ := rankReadExists H (E := E) rj (typed gf' hx).2
      have xv := (vv v).mpr rfl
      obtain ⟨l,y,hl,ly,yv⟩ := (hz v).mp (inc v ((hu v).mpr ⟨k,x,hk,hx,xv⟩))
      exact ⟨l,y,hl,ly,(rankReadReflect H tower' ja lad oa xv yv).mp rfl⟩
    · intro h v hv
      obtain ⟨k,x,hk,hx,xv⟩ := (hu v).mp hv
      obtain ⟨l,y,hl,ly,xy⟩ := h k x hk hx
      obtain ⟨u,eu⟩ := rankReadExists H (E := E) rj (typed gg' ly).2
      have yu := (eu u).mpr rfl
      have kv := (rankReadReflect H tower' ja lad oa xv yu).mpr xy
      exact (hz v).mpr ⟨l,y,hl,ly,kv.symm ▸ yu⟩
  exact ⟨fun e => ⟨(m gf gg hU hZ).mp fun x hx => e ▸ hx,
    (m gg gf hZ hU).mp fun x hx => e.symm ▸ hx⟩,
    fun ⟨h,k⟩ => ext H fun z => ⟨(m gf gg hU hZ).mpr h z,(m gg gf hZ hU).mpr k z⟩⟩

/-- Root address nodes carry a fixed sentinel; non-root nodes carry
a tagged value of their indicated parent. These tags are internal pairs. -/
inductive TaggedParent (z one : V) : Option V → V → Prop where
  | root {t : V} : pair t z z → TaggedParent z one none t
  | child {u t : V} : pair t one u → TaggedParent z one (some u) t

theorem taggedParentInj {z one t : V} {u v : Option V} (h01 : z ≠ one)
    (h : TaggedParent z one u t) (k : TaggedParent z one v t) : u = v := by
  cases h with
  | root h =>
    cases k with
    | root _ => rfl
    | child k => exact (h01 (pairInj h k).1).elim
  | child h =>
    cases k with
    | root k => exact (h01 (pairInj k h).1).elim
    | child k => exact congrArg some (pairInj h k).2

theorem addressedValuePairExact (H : ZF V) {z one U V' p q A B : V} {u v : Option V}
    (h01 : z ≠ one) (hp : TaggedParent z one u p) (hq : TaggedParent z one v q)
    (pa : pair A U p) (qb : pair B V' q) :
    A = B ↔ U = V' ∧ u = v := by
  constructor
  · rintro rfl
    obtain ⟨e,f⟩ := pairInj pa qb
    exact ⟨e,taggedParentInj h01 hp (f.symm ▸ hq)⟩
  · rintro ⟨rfl,rfl⟩
    have eq : p = q := by
      cases hp with
      | root hp => cases hq with | root hq => exact pairEq H hp hq
      | child hp => cases hq with | child hq => exact pairEq H hp hq
    subst q
    exact pairEq H pa qb

end IU4102.Native
