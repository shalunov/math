import Inner824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}

namespace ZF
variable (h : ZF M)
include h
theorem pair_in_power {U x y : M.obj} (hx : M.mem x U) (hy : M.mem y U) :
    M.mem (M.pair x y) (M.power U) := by
  apply (h.power_spec ..).mpr
  intro z hz
  rcases (h.pair_spec ..).mp hz with rfl | rfl
  · exact hx
  · exact hy
theorem ordered_in {U x y : M.obj} (hx : M.mem x U) (hy : M.mem y U) :
    M.mem (M.ordered x y) (M.power (M.power U)) :=
  h.pair_in_power (h.pair_in_power hx hx) (h.pair_in_power hx hy)

theorem add_iff (a b t : M.obj) :
    M.mem t (M.sUnion (M.pair a (M.singleton b))) ↔ M.mem t a ∨ t = b := by
  rw [h.union_spec]
  constructor
  · rintro ⟨u,hu,ht⟩
    rcases (h.pair_spec ..).mp hu with e | e
    · exact .inl (e ▸ ht)
    · rw [e] at ht
      exact .inr (((h.pair_spec ..).mp ht).elim id id)
  · rintro (e|e)
    · exact ⟨_,(h.pair_spec ..).mpr (.inl rfl),e⟩
    · exact ⟨_,(h.pair_spec ..).mpr (.inr rfl),(h.pair_spec ..).mpr (.inl e)⟩

omit h in
theorem range_of_map {g X Y t : M.obj} (hg : M.Map g X Y) (ht : M.mem t g) :
    ∃ x y, M.mem x X ∧ M.mem y Y ∧ t = M.ordered x y := by
  obtain ⟨x,hx,e⟩ := hg.1 _ ht
  exact ⟨x,_,hx,(hg.2 x hx).1,e⟩

theorem map_via_cells (g X Y : M.obj) :
    M.Map g X Y ↔
      (∀ t, M.mem t g → ∃ x y, M.mem x X ∧ M.mem y Y ∧ t = M.ordered x y) ∧
      (∀ x, M.mem x X → ∃ y, M.atPair g x y ∧ ∀ z, M.atPair g x z → z = y) := by
  constructor
  · intro a
    exact ⟨fun _ => range_of_map a,fun x hx =>
      ⟨_,(a.2 x hx).2,fun _ hz => (h.fmap a hz).2.symm⟩⟩
  rintro ⟨ran,tot⟩
  constructor
  · intro t ht
    obtain ⟨x,y,hx,_,rfl⟩ := ran _ ht
    obtain ⟨u,xu,uni⟩ := tot x hx
    exact ⟨x,hx,by rw [h.application _ _ _ xu uni,uni _ ht]⟩
  · intro x hx
    obtain ⟨u,xu,uni⟩ := tot x hx
    obtain ⟨v,w,_,hw,eq⟩ := ran _ xu
    obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
    rw [h.application _ _ _ xu uni]
    exact ⟨hw,xu⟩
end ZF

namespace Inner
variable (j : Inner N M)

theorem nat_iff (x : N.obj) : nat M (j.i x) ↔ nat N x := by
  unfold nat
  rw [← j.omega,j.mem]

theorem nat_back {x : M.obj} (hx : nat M x) : ∃ a, nat N a ∧ j.i a = x := by
  unfold nat at hx
  rw [← j.omega] at hx
  exact j.unpack hx

theorem map_iff (g X Y : N.obj) :
    M.Map (j.i g) (j.i X) (j.i Y) ↔ N.Map g X Y := by
  rw [j.outside.map_via_cells,j.inside.map_via_cells]
  constructor
  · rintro ⟨ran,tot⟩
    constructor
    · intro t ht
      obtain ⟨a,b,ha,hb,e⟩ := ran _ ((j.mem ..).mpr ht)
      obtain ⟨x,hx,rfl⟩ := j.unpack ha
      obtain ⟨y,hy,rfl⟩ := j.unpack hb
      exact ⟨x,y,hx,hy,j.inj (e.trans (j.ordered ..).symm)⟩
    · intro x hx
      obtain ⟨a,ha,uni⟩ := tot _ ((j.mem ..).mpr hx)
      obtain ⟨y,hy,rfl⟩ := j.unpair ha
      exact ⟨y,hy,fun _ hz => j.inj (uni _ ((j.at_pair ..).mpr hz))⟩
  · rintro ⟨ran,tot⟩
    constructor
    · intro u hu
      obtain ⟨t,ht,rfl⟩ := j.unpack hu
      obtain ⟨x,y,hx,hy,rfl⟩ := ran _ ht
      exact ⟨_,_,(j.mem ..).mpr hx,(j.mem ..).mpr hy,j.ordered _ _⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := j.unpack ha
      obtain ⟨y,hy,uni⟩ := tot x hx
      refine ⟨_,(j.at_pair ..).mpr hy,?_⟩
      intro b hb
      obtain ⟨z,hz,rfl⟩ := j.unpair hb
      exact congrArg j.i (uni _ hz)

theorem app {g X Y x : N.obj} (hg : N.Map g X Y) (hx : N.mem x X) :
    M.app (j.i g) (j.i x) = j.i (N.app g x) :=
  (j.outside.fmap ((j.map_iff ..).mpr hg) ((j.at_pair ..).mpr (hg.2 x hx).2)).2

theorem two : j.i N.two = M.two := by simp only [Sets.two,Sets.one,j.succ,j.empty]
theorem one : j.i N.one = M.one := by simp only [Sets.one,j.succ,j.empty]
theorem real_iff (x : N.obj) : real M (j.i x) ↔ real N x := by
  unfold real
  rw [← j.two, ← j.omega,j.map_iff]

/-- An internally finite list with entries from an old set is itself old,
even when its length is not standard. No external induction on the list. -/
theorem finite_graph {g n : M.obj} {Y : N.obj} (hn : nat M n)
    (hg : M.Map g n (j.i Y)) : ∃ f, j.i f = g := by
  let U := N.sUnion (N.pair N.omega Y)
  let B := N.power (N.power U)
  let D := N.power B
  have ins : ∀ z, M.mem z (j.i D) → ∀ i, nat M i → ∀ y, M.mem y (j.i Y) →
      M.mem (M.sUnion (M.pair z (M.singleton (M.ordered i y)))) (j.i D) := by
    intro z hz i hi y hy
    obtain ⟨a,ha,rfl⟩ := j.unpack hz
    obtain ⟨x,hx,rfl⟩ := j.nat_back hi
    obtain ⟨v,hv,rfl⟩ := j.unpack hy
    have xu : N.mem x U := (j.inside.union_spec ..).mpr
      ⟨_,(j.inside.pair_spec ..).mpr (.inl rfl),hx⟩
    have vu : N.mem v U := (j.inside.union_spec ..).mpr
      ⟨_,(j.inside.pair_spec ..).mpr (.inr rfl),hv⟩
    have ni : N.mem (N.sUnion (N.pair a (N.singleton (N.ordered x v)))) D := by
      apply (j.inside.power_spec ..).mpr
      intro t ht
      rcases (j.inside.add_iff ..).mp ht with h | e
      · exact (j.inside.power_spec ..).mp ha _ h
      · exact e.symm ▸ j.inside.ordered_in xu vu
    simpa only [j.union,j.pair,Sets.singleton,j.ordered] using (j.mem ..).mpr ni
  let P := fun k => ∃ z, M.mem z (j.i D) ∧ ∀ t, M.mem t z ↔
      M.mem t g ∧ ∃ a b, M.mem a k ∧ t = M.ordered a b
  have p : ∀ k, nat M k → P k := by
    open Syntax in
      let form := someQ (both (.mem 0 2) (.all (equiv (.mem 0 1)
        (both (.mem 0 4) (someQ (someQ (both (.mem 1 4) (ord 2 1 0))))))))
      refine j.outside.omega_induction P form (push (j.i D) fun _ => g) ?_ ?_ ?_
      · intro k
        simp only [form,P,some_ok,both_ok,mem_ok,all_ok,equiv_ok,ord_ok _ j.outside,push]
      · have em : N.mem N.empty D := (j.inside.power_spec ..).mpr
          (fun x hx => False.elim (j.inside.empty_spec x hx))
        refine ⟨M.empty,j.empty ▸ (j.mem ..).mpr em,fun t => ⟨?_,?_⟩⟩
        · exact fun ht => False.elim (j.outside.empty_spec _ ht)
        · rintro ⟨_,a,_,ha,_⟩
          exact False.elim (j.outside.empty_spec _ ha)
      intro k hk
      rintro ⟨z,hz,eq⟩
      by_cases kn : M.mem k n
      · obtain ⟨ky,kg⟩ := hg.2 _ kn
        refine ⟨_,ins z hz k hk _ ky,fun t => ?_⟩
        rw [j.outside.add_iff,eq]
        constructor
        · rintro (⟨ht,a,b,ha,rfl⟩ | rfl)
          · exact ⟨ht,a,b,(j.outside.succ_iff ..).mpr (.inr ha),rfl⟩
          · exact ⟨kg,k,_,(j.outside.succ_iff ..).mpr (.inl rfl),rfl⟩
        · rintro ⟨ht,a,b,ha,rfl⟩
          rcases (j.outside.succ_iff ..).mp ha with rfl | e
          · exact .inr (congrArg (M.ordered _) (j.outside.fmap hg ht).2.symm)
          · exact .inl ⟨ht,a,b,e,rfl⟩
      · refine ⟨z,hz,fun t => ?_⟩
        rw [eq]
        constructor
        · rintro ⟨ht,a,b,ha,rfl⟩
          exact ⟨ht,a,b,(j.outside.succ_iff ..).mpr (.inr ha),rfl⟩
        · rintro ⟨ht,a,b,ha,rfl⟩
          rcases (j.outside.succ_iff ..).mp ha with rfl | e
          · exact False.elim (kn (j.outside.fmap hg ht).1)
          · exact ⟨ht,a,b,e,rfl⟩
  obtain ⟨z,hz,eq⟩ := p n hn
  have e : z = g := by
    apply j.outside.ext
    intro t
    rw [eq]
    refine ⟨And.left,fun ht => ⟨ht,?_⟩⟩
    obtain ⟨a,ha,rfl⟩ := hg.1 _ ht
    exact ⟨a,_,ha,rfl⟩
  exact j.back D g (e ▸ hz)
end Inner
end Brief824
