import IU611Stage

/-! Internal relative constructibility. We use a uniform cumulative
recursion. Its zero, successor and limit equations are proved below. -/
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

def Grow (M : Sets.{u}) (a i f t : M.obj) := ∀ x, M.mem x t ↔
  M.mem x a ∨ ∃ j y, M.mem j i ∧ M.atPair f j y ∧ Defined M y x

theorem D.grow {a i f t : α → M.obj} (ha : E.V a) (hi : E.V i) (hf : E.V f) (ht : E.V t) :
    D E (fun x => Grow M (a x) (i x) (f x) (t x)) := by
  unfold Grow
  repeat' first | apply D.defined | foStep

theorem growExists (a : M.obj) (hf : GraphOn M f i) :
    ∃ t, Grow M a i f t ∧ ∀ u, Grow M a i f u → u = t := by
  let R := fun j d => ∃ y, M.atPair f j y ∧ DefStage M y d
  have h (j) (hj : M.mem j i) : ∃ d, R j d ∧ ∀ u, R j u → u = d := by
    obtain ⟨d,hd⟩ := defExists (M.app f j)
    refine ⟨d,⟨_,hf.2 _ hj,hd⟩,?_⟩
    rintro u ⟨y,hy,hu⟩
    rw [(val hf hy).2] at hu
    exact defUnique hu hd
  obtain ⟨b,hb⟩ := replace i (R:=R) (by unfold R;repeat' first | apply D.defStage | foStep) h
  suffices ht : Grow M a i f (join M a (M.sUnion b)) from
    ⟨_,ht,fun u hu => z.ext _ _ (fun x => (hu x).trans (ht x).symm)⟩
  intro x
  rw [joinH,z.union_spec]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨d,hd,hx⟩
    obtain ⟨j,hj,y,hy,k⟩ := (hb _).mp hd
    exact ⟨_,_,hj,hy,(k _).mp hx⟩
  rintro ⟨j,y,hj,hy,k⟩
  obtain ⟨d,hd⟩ := defExists y
  exact ⟨d,(hb _).mpr ⟨j,hj,_,hy,hd⟩,(hd _).mpr k⟩

def hierarchy (M : Sets.{u}) [ZF M] (a : M.obj) : Rule M where
  law := Grow M a
  describe := fun {_ E _ _ _} => D.grow (E.constant a)
  yield := fun _ _ _ hf => growExists a hf

def Level (M : Sets.{u}) [ZF M] (a i t : M.obj) :=
  M.Ordinal i ∧ (hierarchy M a).Value i t

def Inner (M : Sets.{u}) [ZF M] (a x : M.obj) := ∃ i t, Level M a i t ∧ M.mem x t

theorem D.level {a i t : α → M.obj} (ha : E.V a) (hi : E.V i) (ht : E.V t) :
    D E (fun x => Level M (a x) (i x) (t x)) := by
  unfold Level Rule.Value Rule.Run
  change D E (fun x => M.Ordinal (i x) ∧ ∃ f, (GraphOn M f (i x) ∧
    ∀ j, M.mem j (i x) → ∃ g v, GraphOn M g j ∧ M.sub g f ∧ M.atPair f j v ∧
      Grow M (a x) j g v) ∧ Grow M (a x) (i x) f (t x))
  repeat' first | apply D.grow | foStep

theorem D.inner {a x : α → M.obj} (ha : E.V a) (hx : E.V x) :
    D E (fun u => Inner M (a u) (x u)) := by
  unfold Inner
  repeat' first | apply D.level | foStep

macro "levelStep" : tactic => `(tactic|
  first | apply D.inner | apply D.level | apply D.defined | foStep)

theorem levelExists (a : M.obj) (hi : M.Ordinal i) : ∃ t, Level M a i t := by
  obtain ⟨t,h⟩ := (hierarchy M a).total hi
  exact ⟨t,hi,h⟩

theorem Level.unique (h : Level M a i t) (k : Level M a i v) : t = v :=
  (hierarchy M a).unique h.1 h.2 k.2

theorem Level.mem (h : Level M a i t) (x : M.obj) : M.mem x t ↔
    M.mem x a ∨ ∃ j v, M.mem j i ∧ Level M a j v ∧ Defined M v x := by
  obtain ⟨hi,f,hf,h⟩ := h
  change Grow M a i f t at h
  rw [h]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,v,hj,hv,k⟩
    rw [(val hf.1 hv).2] at k
    exact ⟨_,_,hj,⟨memberOrd hi hj,(hierarchy M a).past hi hf hj⟩,k⟩
  rintro ⟨j,v,hj,hv,k⟩
  rw [(hierarchy M a).unique hv.1 hv.2 ((hierarchy M a).past hi hf hj)] at k
  exact ⟨_,_,hj,hf.1.2 _ hj,k⟩

theorem Level.mono (h : Level M a i t) (k : Level M a j v) (le : M.sub i j) : M.sub t v := by
  intro x hx
  apply (k.mem _).mpr
  rcases (h.mem _).mp hx with ha|⟨l,u,hl,e,b⟩
  · exact .inl ha
  exact .inr ⟨_,_,le _ hl,e,b⟩

theorem Level.lt (h : Level M a i t) (k : Level M a j v) (l : M.mem i j) : M.mem t v :=
  (k.mem _).mpr (.inr ⟨_,_,l,h,selfDefined _⟩)

theorem Level.trans (h : Level M a i t) (ha : M.isTrans a) : M.isTrans t := by
  intro x hx y hy
  rcases (h.mem x).mp hx with h₀|⟨j,v,hj,hv,k⟩
  · exact (h.mem _).mpr (.inl (ha _ h₀ _ hy))
  exact hv.mono h (h.1.1 _ hj) _ (definedSub k _ hy)

theorem levelZero (a : M.obj) : Level M a M.empty a := by
  obtain ⟨t,h⟩ := levelExists a (emptyOrdinal M)
  have e : t = a := z.ext _ _ (fun x => (h.mem x).trans
    ⟨fun k => k.resolve_right (fun ⟨_,_,hi,_⟩ => z.empty_spec _ hi), Or.inl⟩)
  exact e ▸ h

theorem Level.successor (h : Level M a i t) (k : Level M a (M.succ i) v)
    (ha : M.isTrans a) : DefStage M t v := by
  intro x
  constructor
  · intro hx
    rcases (k.mem x).mp hx with h₀|⟨j,u,hj,hu,d⟩
    · exact oldDefined (h.trans ha) ((h.mem _).mpr (.inl h₀))
    rcases succMem.mp hj with lt|rfl
    · exact oldDefined (h.trans ha) ((h.mem _).mpr (.inr ⟨_,_,lt,hu,d⟩))
    rw [h.unique hu]
    exact d
  exact fun d => (k.mem _).mpr (.inr ⟨i,_,succMem.mpr (.inr rfl),h,d⟩)

theorem Level.limit (h : Level M a i t) (hne : i ≠ M.empty)
    (lim : ∀ j, M.mem j i → M.mem (M.succ j) i) (x : M.obj) :
    M.mem x t ↔ ∃ j v, M.mem j i ∧ Level M a j v ∧ M.mem x v := by
  constructor
  · intro hx
    rcases (h.mem _).mp hx with h₀|⟨j,u,hj,hu,k⟩
    · obtain ⟨j,hj,_⟩ := z.foundation _ hne
      obtain ⟨v,hv⟩ := levelExists a (memberOrd h.1 hj)
      exact ⟨_,_,hj,hv,(hv.mem _).mpr (.inl h₀)⟩
    obtain ⟨v,hv⟩ := levelExists a (succOrdinal hu.1)
    exact ⟨_,_,lim _ hj,hv,(hv.mem _).mpr (.inr ⟨j,_,succMem.mpr (.inr rfl),hu,k⟩)⟩
  rintro ⟨_,_,hj,hv,hx⟩
  exact hv.mono h (h.1.1 _ hj) _ hx

theorem Level.height (h : Level M a i t) (ha : M.isTrans a) : M.sub i t := by
  apply Classical.byContradiction
  intro ne
  let P := fun j => ∃ v, Level M a j v ∧ ¬ M.sub j v
  have d : D (Context.base M) P := by unfold P;repeat' levelStep
  obtain ⟨j,_,⟨v,hv,hbad⟩,mn⟩ := leastOrd d ⟨_,h.1,_,h,ne⟩
  apply hbad
  intro l hl
  obtain ⟨u,hu⟩ := levelExists a (memberOrd hv.1 hl)
  have sub : M.sub l u := Classical.byContradiction fun hn => mn _ hl ⟨_,hu,hn⟩
  by_cases h' : M.mem l u
  · exact hu.mono hv (hv.1.1 _ hl) _ h'
  exact (hv.mem _).mpr (.inr ⟨_,_,hl,hu,ordDefined (hu.trans ha) hu.1 sub h'⟩)

theorem Level.inner (h : Level M a i t) : Inner M a t := by
  obtain ⟨v,hv⟩ := levelExists a (succOrdinal h.1)
  exact ⟨_,_,hv,h.lt hv (succMem.mpr (.inr rfl))⟩

theorem innerOrdinal (ha : M.isTrans a) (hi : M.Ordinal i) : Inner M a i := by
  obtain ⟨v,hv⟩ := levelExists a (succOrdinal hi)
  exact ⟨_,_,hv,hv.height ha _ (succMem.mpr (.inr rfl))⟩

theorem Inner.down (h : Inner M a t) (ha : M.isTrans a) (hx : M.mem x t) : Inner M a x := by
  obtain ⟨_,_,hv,ht⟩ := h
  exact ⟨_,_,hv,hv.trans ha _ ht _ hx⟩


end IU611.L
