import IU611Hierarchy

/-! Collection of ordinal bounds from Replacement by least witnesses.
No selection from arbitrary sets of witnesses is needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

theorem compareSub (hi : M.Ordinal i) (hj : M.Ordinal j) : M.sub i j ∨ M.sub j i := by
  rcases ordinalCompare hi hj with rfl|l|l
  · exact .inl (subRefl _)
  · exact .inl (hj.1 _ l)
  exact .inr (hi.1 _ l)

theorem unionOrd (h : Ordinals M a) : M.Ordinal (M.sUnion a) := by
  have ho (x) (hx : M.mem x (M.sUnion a)) : M.Ordinal x := by
    obtain ⟨i,hi,k⟩ := (z.union_spec ..).mp hx
    exact memberOrd (h _ hi) k
  refine ⟨?_,fun x hx => (ho x hx).1,fun x y hx hy => ordinalCompare (ho x hx) (ho y hy)⟩
  intro x hx y hy
  obtain ⟨i,hi,k⟩ := (z.union_spec ..).mp hx
  exact (z.union_spec ..).mpr ⟨i,hi,(h _ hi).1 _ k _ hy⟩

theorem leastUnique {P : M.obj → Prop} (hi : M.Ordinal i) (hj : M.Ordinal j)
    (pi : P i) (pj : P j) (mi : ∀ x, M.mem x i → ¬ P x) (mj : ∀ x, M.mem x j → ¬ P x) : i = j :=
  (ordinalCompare hi hj).resolve_right fun k => k.elim (fun l => mj _ l pi) (fun l => mi _ l pj)

theorem collect (a : M.obj) {R : M.obj → M.obj → Prop} (d : DefRel M R)
    (h : ∀ x, M.mem x a → ∃ i, M.Ordinal i ∧ R x i) :
    ∃ j, M.Ordinal j ∧ ∀ x, M.mem x a → ∃ i, M.sub i j ∧ M.Ordinal i ∧ R x i := by
  let P := fun x i => M.Ordinal i ∧ R x i ∧ ∀ k, M.mem k i → ¬ R x k
  have e (x) (hx : M.mem x a) : ∃ i, P x i ∧ ∀ y, P x y → y = i := by
    obtain ⟨i,hi,pi,mi⟩ := leastOrd (two d ((Context.base M).constant x) root) (h x hx)
    exact ⟨_,⟨hi,pi,mi⟩,fun _ v => leastUnique v.1 hi v.2.1 pi v.2.2 mi⟩
  obtain ⟨b,hb⟩ := replace a (R:=P) (by unfold P;repeat' first | apply two d | foStep) e
  have ho : Ordinals M b := by
    intro i hi
    obtain ⟨_,_,hi,_⟩ := (hb _).mp hi
    exact hi
  refine ⟨_,unionOrd ho,fun x hx => ?_⟩
  obtain ⟨i,hi,_⟩ := e _ hx
  exact ⟨i,fun _ k => (z.union_spec ..).mpr ⟨_,(hb _).mpr ⟨_,hx,hi⟩,k⟩,hi.1,hi.2.1⟩

theorem boundSet (h : ∀ x, M.mem x b → Inner M a x) :
    ∃ i t, Level M a i t ∧ M.sub b t := by
  let R := fun x i => ∃ t, Level M a i t ∧ M.mem x t
  have d : DefRel M R := by apply D.binary;unfold R;repeat' levelStep
  have ht (x) (hx : M.mem x b) : ∃ i, M.Ordinal i ∧ R x i := by
    obtain ⟨_,_,hu,k⟩ := h _ hx
    exact ⟨_,hu.1,_,hu,k⟩
  obtain ⟨j,hj,hb⟩ := collect b d ht
  obtain ⟨v,hv⟩ := levelExists a hj
  refine ⟨_,_,hv,fun x hx => ?_⟩
  obtain ⟨_,sub,_,_,hu,k⟩ := hb x hx
  exact hu.mono hv sub _ k

theorem D.holds {a : α → M.obj} {s : α → Nat → M.obj} (ha : E.V a)
    (hs : ∀ i, E.V (fun x => s x i)) (φ : Formula) :
    D E (fun x => Holds M (Inner M (a x)) (s x) φ) := by
  induction φ generalizing α with
  | eq i j => exact D.eq (hs i) (hs j)
  | mem i j => exact D.mem (hs i) (hs j)
  | bot => exact ⟨.bot,fun _ => env M.empty,fun _ => E.constant _,fun _ => Iff.rfl⟩
  | imp φ ψ ih jh => exact (ih ha hs).imp (jh ha hs)
  | all φ ih =>
    simp only [Holds]
    apply D.all
    apply D.imp (D.inner (there ha) here)
    apply ih (s:=fun x => push x.2 (s x.1)) (there ha)
    rintro (_|i)
    · exact here
    exact there (hs i)

def InL (M : Sets.{u}) [ZF M] (a : M.obj) (φ : Formula) (s : Nat → M.obj) :=
  Holds M (Inner M a) s φ

theorem D.eval {a : α → M.obj} {s : α → Nat → M.obj} (ha : E.V a)
    (hs : ∀ i, E.V (fun x => s x i)) (φ : Formula) :
    D E (fun x => InL M (a x) φ (s x)) := D.holds ha hs φ

end IU611.L
