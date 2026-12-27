import IU611Obstruction

/-! The family of sets of ordinals has a simultaneous assignment of
well-orders to its transitive closures. This part needs no choice at all. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

def Lower (M : Sets.{u}) (a x : M.obj) :=
  M.mem x a ∨ ∃ y, M.mem y a ∧ M.mem x y

def closure (M : Sets.{u}) (a : M.obj) :=
  M.sUnion (M.pair (M.singleton a) (M.sUnion (M.pair a (M.sUnion a))))

def ByOrdinal (M : Sets.{u}) (a t : M.obj) :=
  ∃ x y, t = M.ordered x y ∧ Lower M a x ∧
    (y = a ∨ (Lower M a y ∧ M.mem x y))

def Ordinals (M : Sets.{u}) (a : M.obj) := ∀ x, M.mem x a → M.Ordinal x

variable {a b x y t r w : M.obj}

omit z in
theorem memberOrd {a x : M.obj} (h : M.Ordinal a) (k : M.mem x a) : M.Ordinal x :=
  ⟨h.2.1 _ k,fun _ hi => h.2.1 _ (h.1 _ k _ hi),
    fun _ _ hi hj => h.2.2 _ _ (h.1 _ k _ hi) (h.1 _ k _ hj)⟩

omit z in
theorem lowerOrd (h : Ordinals M a) (hx : Lower M a x) : M.Ordinal x := by
  rcases hx with hx | ⟨y,hy,hx⟩
  · exact h x hx
  exact memberOrd (h y hy) hx

omit z in
theorem lowerSub (h : Ordinals M a) (hx : Lower M a x) (hy : M.mem y x) : Lower M a y := by
  rcases hx with hx | ⟨u,hu,hx⟩
  · exact Or.inr ⟨_,hx,hy⟩
  exact Or.inr ⟨u,hu,(h u hu).1 _ hx _ hy⟩

theorem notLower : ¬ Lower M a a := by
  rintro (h | ⟨x,h,k⟩)
  · exact irreflexive _ h
  have hm : M.mem a (M.pair a x) := (z.pair_spec ..).mpr (Or.inl rfl)
  have hn : M.mem x (M.pair a x) := (z.pair_spec ..).mpr (Or.inr rfl)
  obtain ⟨b,hb,he⟩ := z.foundation (M.pair a x) (fun e => z.empty_spec _ (e ▸ hm))
  rcases (z.pair_spec ..).mp hb with rfl | rfl
  · exact he _ h hn
  exact he _ k hm

theorem closureMem : M.mem x (closure M a) ↔ x = a ∨ Lower M a x := by
  rw [closure,joinMem,single,joinMem,z.union_spec]
  rfl

theorem closureTC (h : Ordinals M a) : TC M a (closure M a) := by
  refine ⟨closureMem.mpr (.inl rfl),?_,?_⟩
  · intro i hi j hj
    apply closureMem.mpr
    right
    rcases closureMem.mp hi with rfl|k
    · exact Or.inl hj
    exact lowerSub h k hj
  intro b ha hb i hi
  rcases closureMem.mp hi with rfl|k|⟨j,hj,k⟩
  · exact ha
  · exact hb _ ha _ k
  exact hb _ (hb _ ha _ hj) _ k

theorem ordinalOrder (h : Ordinals M a) (hr : ∀ t, M.mem t r ↔ ByOrdinal M a t) :
    WellOrder M r (closure M a) := by
  have rel (i j) : M.atPair r i j ↔ Lower M a i ∧ (j = a ∨ (Lower M a j ∧ M.mem i j)) := by
    rw [Sets.atPair,hr]
    constructor
    · rintro ⟨x,y,e,hx,hy⟩
      obtain ⟨rfl,rfl⟩ := orderedEq.mp e
      exact ⟨hx,hy⟩
    exact fun k => ⟨_,_,rfl,k⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,j,rfl,hi,hj⟩ := (hr _).mp ht
    exact ⟨i,j,closureMem.mpr (.inr hi),closureMem.mpr (hj.imp id And.left),rfl⟩
  · intro i _ hii
    obtain ⟨hi,k⟩ := (rel _ _).mp hii
    rcases k with rfl|⟨_,k⟩
    · exact notLower hi
    exact irreflexive _ k
  · intro i j k _ _ _ hij hjk
    obtain ⟨hi,ij⟩ := (rel _ _).mp hij
    obtain ⟨hj,jk⟩ := (rel _ _).mp hjk
    refine (rel _ _).mpr ⟨hi,?_⟩
    rcases jk with rfl|⟨hk,jk⟩
    · exact Or.inl rfl
    rcases ij with rfl|⟨_,ij⟩
    · exact (notLower hj).elim
    exact Or.inr ⟨hk,(lowerOrd h hk).1 _ jk _ ij⟩
  · intro i j hi hj
    rw [rel,rel]
    rcases closureMem.mp hi with rfl|hi <;> rcases closureMem.mp hj with rfl|hj
    · exact .inl rfl
    · exact .inr (.inr ⟨hj,.inl rfl⟩)
    · exact .inr (.inl ⟨hi,.inl rfl⟩)
    rcases ordinalCompare (lowerOrd h hi) (lowerOrd h hj) with e|e|e
    · exact .inl e
    · exact .inr (.inl ⟨hi,.inr ⟨hj,e⟩⟩)
    exact .inr (.inr ⟨hj,.inr ⟨hi,e⟩⟩)
  intro b _ ne
  obtain ⟨i,hi,_⟩ := z.foundation _ ne
  by_cases hb : ∃ j, M.mem j b ∧ j ≠ a
  · obtain ⟨j,hj,hja⟩ := hb
    have dp : DefPred M (fun x => x ≠ a) :=
      ⟨F.neg (.eq 0 1),env a,fun _ => Iff.rfl⟩
    obtain ⟨k,hk,hka,hm⟩ := minimal dp hj hja
    refine ⟨k,hk,fun x hx h' => ?_⟩
    obtain ⟨hl,l⟩ := (rel _ _).mp h'
    exact hm x hx ((l.resolve_left hka).2) (fun e => notLower (e ▸ hl))
  have all (j) (hj : M.mem j b) : j = a := Classical.byContradiction (fun e => hb ⟨j,hj,e⟩)
  exact ⟨i,hi,fun j hj e => notLower ((all j hj) ▸ ((rel _ _).mp e).1)⟩

namespace F
def lower (a x : Nat) := disj (.mem x a)
  (ex (conj (.mem 0 (a+1)) (.mem (x+1) 0)))

def inOrder (a t : Nat) := ex (ex (conj (op (t+2) 1 0) (conj (lower (a+2) 1)
  (disj (.eq 0 (a+2)) (conj (lower (a+2) 0) (.mem 1 0))))))

@[simp] theorem inOrderH {s : Nat → M.obj} {i j : Nat} :
    Formula.holds M.mem s (inOrder i j) ↔ ByOrdinal M (s i) (s j) := by
  simp [inOrder,lower,ByOrdinal,Lower,push]
end F

theorem orderFamily (h : ∀ a, M.mem a w → Ordinals M a) : Simultaneous M w := by
  let b := M.sUnion (M.pair w (M.sUnion (M.pair (M.sUnion w) (M.sUnion (M.sUnion w)))))
  have sub (a) (ha : M.mem a w) : M.sub (closure M a) b := by
    intro x hx
    apply joinMem.mpr
    rcases closureMem.mp hx with rfl|k|⟨y,hy,hxy⟩
    · exact .inl ha
    · exact .inr (joinMem.mpr (.inl ((z.union_spec ..).mpr ⟨_,ha,k⟩)))
    exact .inr (joinMem.mpr (.inr ((z.union_spec ..).mpr
      ⟨_,(z.union_spec ..).mpr ⟨_,ha,hy⟩,hxy⟩)))
  let P := fun a r => ∀ t, M.mem t r ↔ ByOrdinal M a t
  have dp : DefRel M P := ⟨.all (F.iffP (.mem 0 1) (F.inOrder 2 0)),env w,
    fun a r => by simp [P,push]⟩
  have ht (a) (ha : M.mem a w) : ∃ r, M.mem r (M.power (rect M b b)) ∧ P a r := by
    obtain ⟨r,hr⟩ := z.separation (F.inOrder 1 0) (env a) (rect M b b)
    have spec (t) : M.mem t r ↔ M.mem t (rect M b b) ∧ ByOrdinal M a t := by
      rw [hr,F.inOrderH];rfl
    refine ⟨r,(z.power_spec ..).mpr (fun t hn => ((spec _).mp hn).1),fun t => ?_⟩
    rw [spec]
    refine ⟨And.right,fun k => ⟨?_,k⟩⟩
    obtain ⟨x,y,rfl,hx,hy⟩ := k
    exact rectMem (sub _ ha _ (closureMem.mpr (.inr hx)))
      (sub _ ha _ (closureMem.mpr (hy.imp id And.left)))
  obtain ⟨g,hg,k⟩ := makeGraph dp ht
    (fun _ _ _ _ _ _ hm hn => z.ext _ _ (fun t => (hm t).trans (hn t).symm))
  exact ⟨g,graph hg,fun a ha => ⟨_,closureTC (h _ ha),ordinalOrder (h _ ha) (k _ ha)⟩⟩

theorem wAttains (hw : IsW M w) : Simultaneous M w ∧ M.AtMost w w := by
  have h (a) (ha : M.mem a w) : Ordinals M a := fun x hx =>
    ((z.omegaOne_spec x).mp (((hw _).mp ha).1 _ hx)).1
  exact ⟨orderFamily h,subsetInj (subRefl _)⟩

end IU611
