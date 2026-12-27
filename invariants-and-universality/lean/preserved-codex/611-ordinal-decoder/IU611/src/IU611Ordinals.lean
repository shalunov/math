import IU611Objects

/-! Internal ordinals and the index sets for finite changes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

omit z in
theorem subRefl (a : M.obj) : M.sub a a := fun _ h => h

omit z in
theorem subsetTrans {a b c : M.obj} (h : M.sub a b) (k : M.sub b c) :
    M.sub a c := fun x hx => k x (h x hx)

theorem subExt {a b : M.obj} (h : M.sub a b) (k : M.sub b a) : a = b :=
  z.ext _ _ (fun x => ⟨h x,k x⟩)

theorem succMem {x a : M.obj} : M.mem x (M.succ a) ↔ M.mem x a ∨ x = a := by
  rw [Sets.succ, joinMem, single]

theorem irreflexive (x : M.obj) : ¬ M.mem x x := by
  intro hx
  have hs : M.mem x (M.singleton x) := single.mpr rfl
  obtain ⟨t, ht, hm⟩ := z.foundation (M.singleton x) (fun e =>
    z.empty_spec _ (e ▸ hs))
  obtain rfl := single.mp ht
  exact hm _ hx hs

theorem succTrans {x : M.obj} (hx : M.isTrans x) : M.isTrans (M.succ x) := by
  intro a ha b hb
  apply succMem.mpr
  left
  rcases succMem.mp ha with h | rfl
  · exact hx _ h _ hb
  exact hb

theorem succOrdinal {x : M.obj} (hx : M.Ordinal x) : M.Ordinal (M.succ x) := by
  refine ⟨succTrans hx.1,?_,?_⟩
  · intro a ha
    exact (succMem.mp ha).elim (hx.2.1 _) (fun e => e.symm ▸ hx.1)
  intro a b ha hb
  rcases succMem.mp ha with h | rfl <;> rcases succMem.mp hb with k | rfl
  · exact hx.2.2 a b h k
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr k)
  exact Or.inl rfl

namespace F

def trans (a : Nat) : Formula := .all (.imp (.mem 0 (a+1)) (sub 0 (a+1)))

def ord (a : Nat) : Formula :=
  conj (trans a) (conj (.all (.imp (.mem 0 (a+1)) (trans 0)))
    (.all (.all (.imp (.mem 1 (a+2)) (.imp (.mem 0 (a+2))
      (disj (.eq 1 0) (disj (.mem 1 0) (.mem 0 1))))))))

omit z in
@[simp] theorem transH {s : Nat → M.obj} {a : Nat} :
    Formula.holds M.mem s (trans a) ↔ M.isTrans (s a) := by
  simp [trans, push, Sets.isTrans]

omit z in
@[simp] theorem ordH {s : Nat → M.obj} {a : Nat} :
    Formula.holds M.mem s (ord a) ↔ M.Ordinal (s a) := by
  simp [ord, push, Sets.Ordinal]

end F

theorem emptyOrdinal (M : Sets.{u}) [Z : ZF M] : M.Ordinal M.empty :=
  ⟨fun _ h => (Z.empty_spec _ h).elim, fun _ h => (Z.empty_spec _ h).elim,
    fun _ _ h => (Z.empty_spec _ h).elim⟩

theorem natOrdinal {n : M.obj} (h : M.mem n M.omega) : M.Ordinal n := by
  obtain ⟨s,hs⟩ := z.separation (F.ord 0) (env M.empty) M.omega
  have spec (x) : M.mem x s ↔ M.mem x M.omega ∧ M.Ordinal x := by
    rw [hs, F.ordH]; rfl
  have ind : M.inductiveSet s := by
    refine ⟨(spec _).mpr ⟨z.infinity.1.1,emptyOrdinal M⟩,?_⟩
    intro x hx
    obtain ⟨ha,hb⟩ := (spec x).mp hx
    exact (spec _).mpr ⟨z.infinity.1.2 x ha,succOrdinal hb⟩
  exact ((spec _).mp (z.infinity.2 s ind n h)).2

theorem omegaTrans (M : Sets.{u}) [Z : ZF M] : M.isTrans M.omega := by
  obtain ⟨s,hs⟩ := Z.separation (F.sub 0 1) (env M.omega) M.omega
  have spec (x) : M.mem x s ↔ M.mem x M.omega ∧ M.sub x M.omega := by
    rw [hs, F.subH]; rfl
  have ind : M.inductiveSet s := by
    refine ⟨(spec _).mpr ⟨Z.infinity.1.1,fun _ h => (Z.empty_spec _ h).elim⟩,?_⟩
    intro x hx
    obtain ⟨ha,hb⟩ := (spec x).mp hx
    exact (spec _).mpr ⟨Z.infinity.1.2 x ha,fun t ht =>
      (succMem.mp ht).elim (hb t) (fun e => e.symm ▸ ha)⟩
  exact fun x hx => ((spec _).mp (Z.infinity.2 s ind x hx)).2

theorem ordinalSub {a b : M.obj} (ha : M.isTrans a) (hb : M.Ordinal b) (h : M.sub a b) :
    a = b ∨ M.mem a b := by
  by_cases e : a = b
  · exact Or.inl e
  obtain ⟨d, hd⟩ := z.separation (F.neg (.mem 0 1)) (env a) b
  have spec (x) : M.mem x d ↔ M.mem x b ∧ ¬ M.mem x a := by
    rw [hd, F.negH]; rfl
  have ne : d ≠ M.empty := by
    intro k
    apply e
    apply subExt h
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact z.empty_spec x (k ▸ (spec x).mpr ⟨hx,hn⟩)
  obtain ⟨x,hx,minimal⟩ := z.foundation d ne
  obtain ⟨hxb,hxa⟩ := (spec x).mp hx
  have eq : a = x := by
    apply subExt
    · intro y hy
      rcases hb.2.2 _ _ (h y hy) hxb with rfl | hyx | hxy
      · exact (hxa hy).elim
      · exact hyx
      exact (hxa (ha y hy x hxy)).elim
    intro y hy
    apply Classical.byContradiction
    intro hn
    exact minimal _ hy ((spec _).mpr ⟨hb.1 x hxb y hy,hn⟩)
  exact Or.inr (eq.symm ▸ hxb)

theorem ordinalCompare {a b : M.obj} (ha : M.Ordinal a) (hb : M.Ordinal b) :
    a = b ∨ M.mem a b ∨ M.mem b a := by
  obtain ⟨d, hd⟩ := z.separation (.mem 0 1) (env b) a
  have spec (x) : M.mem x d ↔ M.mem x a ∧ M.mem x b := hd x
  have trans : M.isTrans d := by
    intro x hx y hy
    obtain ⟨h,k⟩ := (spec _).mp hx
    exact (spec _).mpr ⟨ha.1 x h y hy,hb.1 x k y hy⟩
  have h := ordinalSub trans ha (fun x hx => ((spec x).mp hx).1)
  have k := ordinalSub trans hb (fun x hx => ((spec x).mp hx).2)
  rcases h with rfl | h <;> rcases k with rfl | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl k)
  · exact Or.inr (Or.inr h)
  exact (irreflexive d ((spec d).mpr ⟨h,k⟩)).elim

theorem omegaOrdinal (M : Sets.{u}) [Z : ZF M] : M.Ordinal M.omega :=
  ⟨omegaTrans M,fun _ h => (natOrdinal h).1,
   fun _ _ h k => ordinalCompare (natOrdinal h) (natOrdinal k)⟩

theorem e0Refl (x : M.obj) : E0 M x x := ⟨_,z.infinity.1.1,fun _ _ _ => rfl⟩

omit z in
theorem e0Symm {x y : M.obj} (h : E0 M x y) : E0 M y x := by
  obtain ⟨n,hn,k⟩ := h
  exact ⟨n,hn,fun i hi h' => (k i hi h').symm⟩

theorem e0Trans {x y v : M.obj} (h : E0 M x y) (k : E0 M y v) : E0 M x v := by
  obtain ⟨n,hn,hn'⟩ := h
  obtain ⟨m,hm,hm'⟩ := k
  have bound : ∃ t, M.mem t M.omega ∧ M.sub n t ∧ M.sub m t := by
    rcases (omegaOrdinal M).2.2 n m hn hm with rfl | hnm | hmn
    · exact ⟨n,hn,subRefl _,subRefl _⟩
    · exact ⟨m,hm,(natOrdinal hm).1 _ hnm,subRefl _⟩
    exact ⟨n,hn,subRefl _,(natOrdinal hn).1 _ hmn⟩
  obtain ⟨t,ht,hnt,hmt⟩ := bound
  exact ⟨t,ht,fun i hi h' => (hn' i hi (fun hx => h' (hnt i hx))).trans
    (hm' i hi (fun hx => h' (hmt i hx)))⟩

end IU611
