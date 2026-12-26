import IU622Relations
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

theorem restrict_map (Z : ZF M) {f a b c : M.obj} (h : M.Map f b c) (k : M.sub a b) :
    ∃ g, M.Map g a c ∧ ∀ x, M.mem x a → M.app g x = M.app f x := by
  let s : Nat → M.obj := fun _ => a
  let e : Env M M.obj := ⟨fun p => push p s⟩
  have vp : V e id := ⟨0, fun _ => rfl⟩
  have va : V e (fun _ => a) := ⟨1, fun _ => rfl⟩
  have P : D e (fun p => ∃ x y, M.mem x a ∧ p = M.ordered x y) := by
    apply D.ex
    apply D.ex
    exact ((last e).up.mem va.up.up).and (V.ordered Z (last e).up (last e.up) vp.up.up)
  obtain ⟨g,hg⟩ := separate Z s f _ P
  have spec : Graph M g a c := by
    constructor
    · exact fun p hp => ((hg _).mp hp).2
    · intro x hx
      have r := h.2 x (k x hx)
      exact ⟨_,r.1,(hg _).mpr ⟨r.2,x,_,hx,rfl⟩,fun _ hz => (value Z h ((hg _).mp hz).1).2⟩
  have m := (graph_iff Z _ _ _).mp spec
  exact ⟨g,m,fun x hx => (value Z h ((hg _).mp (m.2 _ hx).2).1).2⟩

theorem atMost_sub (Z : ZF M) {a b c : M.obj} (k : M.sub a b) (h : M.AtMost b c) :
    M.AtMost a c := by
  obtain ⟨f,hf,inj⟩ := h
  obtain ⟨g,hg,eq⟩ := restrict_map Z hf k
  refine ⟨g,hg,?_⟩
  intro x y hx hy E
  rw [eq x hx,eq y hy] at E
  exact inj _ _ (k _ hx) (k _ hy) E

theorem map_ext (Z : ZF M) {a b f g : M.obj} (h : M.Map f a b) (k : M.Map g a b)
    (r : ∀ x, M.mem x a → M.app f x = M.app g x) : f = g := by
  apply Z.ext
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := h.1 _ hp
    rw [r x hx]
    exact (k.2 x hx).2
  · intro hp
    obtain ⟨x,hx,rfl⟩ := k.1 _ hp
    rw [← r x hx]
    exact (h.2 x hx).2

variable {u : Mode}
namespace Data
variable (L : Data M u)

theorem cls_unique (Z : ZF M) {a r B B' : M.obj}
    (p : ClassOf M L.E L.C a r B) (q : ClassOf M L.E L.C a r B') : B = B' := by
  obtain ⟨e,he,h⟩ := p
  obtain ⟨g,hg,k⟩ := q
  have t := (value Z L.relations he).2.trans (value Z L.relations hg).2.symm
  subst g
  exact Z.ext _ _ fun z => (h z).trans (k z).symm

theorem unique_tuple (Z : ZF M) {n a t x m d d' : M.obj}
    (ha : M.Map a n L.κ) (ht : M.Map t n m) (hx : M.Map x m L.C)
    (hd : M.Map d n L.D) (hd' : M.Map d' n L.D)
    (r : Realizes M L.E L.C n a t x d) (r' : Realizes M L.E L.C n a t x d') :
    d = d' := by
  apply map_ext Z hd hd'
  intro j hj
  obtain ⟨b,k,q,B,_,hb,hk,hq,hB,rfl,hw⟩ := r j hj
  obtain ⟨b',k',q',B',_,hb',hk',hq',hB',rfl,hw'⟩ := r' j hj
  have b0 := (value Z ha hb).2.trans (value Z ha hb').2.symm
  have k0 := (value Z ht hk).2.trans (value Z ht hk').2.symm
  subst b' k'
  have q0 := (value Z hx hq).2.trans (value Z hx hq').2.symm
  subst q'
  have B0 := L.cls_unique Z hB hB'
  subst B'
  exact (value Z hd hw).2.symm.trans (value Z hd' hw').2

theorem hits_small (Z : ZF M) {w : M.obj} (hw : M.mem w L.cod) :
    ∃ Q, M.AtMost Q M.omega ∧ ∀ y, Hits M u w y → M.mem y Q := by
  have h := L.outputs w hw
  cases u with
  | hc =>
    obtain ⟨T,hT,ht⟩ := h
    refine ⟨T,ht,?_⟩
    rintro y ⟨U,hU,hy⟩
    rw [tc_unique Z hU hT] at hy
    exact hy
  | tagged =>
    obtain ⟨a,r,B,ha,hr,hB,rfl⟩ := (L.tagged _).mp h
    refine ⟨B,L.small _ _ _ ha hr hB,?_⟩
    rintro y ⟨b,Q,e,hy⟩
    rw [(ord_inj Z e).2]
    exact hy

/-- Separation applies to a section even if the family, its row relations
and its output sets have no real codes. -/
theorem section_set (Z : ZF M) (i n a t x : M.obj) :
    ∃ S, ∀ y, M.mem y S ↔ M.mem y L.C ∧ Bad M u L.E L.C L.D L.F i n a t x y := by
  let s := push L.E (push L.C (push L.D (push L.F (push i (push n (push a (push t (fun _ => x))))))))
  apply separate Z s L.C
  exact V.bad Z u ⟨1,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩ ⟨3,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩
    ⟨5,fun _ => rfl⟩ ⟨6,fun _ => rfl⟩ ⟨7,fun _ => rfl⟩ ⟨8,fun _ => rfl⟩
    ⟨9,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩

/-- Internal countability, witnessed by a member of the model. No cardinal
bound on the collection of parameters is needed. -/
theorem countable_last (Z : ZF M) {i n a t x m : M.obj}
    (hi : M.mem i L.δ) (hn : M.mem n M.omega) (ha : M.Map a n L.κ)
    (ht : M.Map t n m) (hx : M.Map x m L.C) :
    ∃ S, (∀ y, M.mem y S ↔ M.mem y L.C ∧ Bad M u L.E L.C L.D L.F i n a t x y) ∧
      M.AtMost S M.omega := by
  obtain ⟨S,hS⟩ := L.section_set Z i n a t x
  refine ⟨S,hS,?_⟩
  by_cases ne : ∃ y, M.mem y S
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨d,f,w,hd,r,hf,hw,_⟩ := ((hS _).mp hy).2
    have ef := (value Z L.family hf).2
    subst f
    have ew := (value Z (L.functions i hi) hw).2
    subst w
    obtain ⟨Q,hQ,h⟩ := L.hits_small Z ((L.functions i hi).2 d ((L.finite d).mpr ⟨n,hn,hd⟩)).1
    apply atMost_sub Z _ hQ
    intro z hz
    obtain ⟨d',f',w',hd',r',hf',hw',hit⟩ := ((hS _).mp hz).2
    have e := L.unique_tuple Z ha ht hx hd hd' r r'
    subst d'
    have ef' := (value Z L.family hf').2
    subst f'
    have ew' := (value Z (L.functions i hi) hw').2
    subst w'
    exact h _ hit
  · exact ⟨M.empty,⟨fun _ h => (Z.empty _ h).elim,
      fun x hx => (ne ⟨x,hx⟩).elim⟩,fun x _ hx => (ne ⟨x,hx⟩).elim⟩

end Data
end IU622
