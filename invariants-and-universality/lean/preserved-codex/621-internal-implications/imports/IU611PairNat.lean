import IU611OrderW

/-! A definable injection of ω × ω into ω, with internal (possibly
nonstandard) indices. This auxiliary pairing is used only for real codes
of countable ordinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}

def RecSeq (M : Sets.{u}) (f a t : M.obj) : Prop :=
  get M t M.empty = a ∧ ∀ i, M.mem i M.omega →
    get M t (M.succ i) = get M f (get M t i)

theorem trajectories (hb : Space M B) (hf : M.Map f M.omega M.omega) :
    ∃ p, M.Map p M.omega B ∧ ∀ a, M.mem a M.omega → RecSeq M f a (p ◃ a) := by
  have dp : DefRel M (RecSeq M f) := by
    refine ⟨conj (T.eq (.app 0 2) 1) (.all (.imp (.mem 0 4)
      (T.eq (.app 1 (.succ 0)) (.app 5 (.app 1 0))))),
      push M.empty (push M.omega (env f)),fun a t => ?_⟩
    simp [RecSeq,eval,push,env]
  have ht (a) (ha : M.mem a M.omega) : ∃ t, M.mem t B ∧ RecSeq M f a t := by
    let Q := fun x y => y ◃ M.empty = a ∧
      ∀ i, M.mem i M.omega → y ◃ (M.succ i) = f ◃ (x ◃ i)
    have dq : DefRel M Q := by
      refine ⟨conj (T.eq (.app 0 2) 3) (.all (.imp (.mem 0 5)
        (T.eq (.app 1 (.succ 0)) (.app 6 (.app 2 0))))),
        push M.empty (push a (push M.omega (env f))),fun x y => ?_⟩
      simp [Q,eval,push,env]
    refine fixedBy (P := Q) hb dq ?_ ?_
    · intro x hx
      have hm := (hb _).mp hx
      obtain ⟨y,hy,e⟩ := compose hm hf
      obtain ⟨t,ht,h0,k⟩ := consB hb ha ((hb _).mpr hy)
      refine ⟨t,ht,h0,fun i hi => ?_⟩
      rw [k _ hi,getMap hy hi,e i hi,getMap hm hi,getMap hf (hm.2 _ hi).1]
    rintro n hn x y v w _ _ ⟨h,k⟩ ⟨h',k'⟩ e
    rcases pred hn with rfl | ⟨j,hj,rfl⟩
    · exact h.trans h'.symm
    rw [k _ hj,k' _ hj,e j (succMem.mpr (.inr rfl))]
  have hu (a) (_ : M.mem a M.omega) (t s) (ht : M.mem t B) (hs : M.mem s B)
      (h : RecSeq M f a t) (k : RecSeq M f a s) : t = s := by
    apply streamEq ((hb _).mp ht) ((hb _).mp hs)
    refine induct ⟨T.eq (.app 1 0) (.app 2 0),push t (env s),fun i => by
      simp [eval,push,env]⟩ (h.1.trans k.1.symm) ?_
    intro i hi e
    rw [h.2 i hi,k.2 i hi,e]
  obtain ⟨p,hp,k⟩ := makeGraph dp ht hu
  exact ⟨p,hp,fun a ha => by rw [getMap hp ha]; exact k a ha⟩

theorem doubling :
    ∃ d, Baire M d ∧ d ◃ M.empty = M.empty ∧
      ∀ i, M.mem i M.omega → d ◃ (M.succ i) = M.succ (M.succ (d ◃ i)) := by
  obtain ⟨b,hb⟩ := powerMaps M.omega M.omega
  have dp : DefRel M (fun i y => y = M.succ (M.succ i)) :=
    ⟨T.eq 0 (.succ (.succ 1)),env M.empty,fun i y => by simp [eval,push]⟩
  obtain ⟨g,hg,e⟩ := makeGraph (a := M.omega) (b := M.omega) dp
    (fun _ h => ⟨_,z.infinity.1.2 _ (z.infinity.1.2 _ h),rfl⟩)
    (fun _ _ _ _ _ _ h k => h.trans k.symm)
  obtain ⟨p,hp,k⟩ := trajectories hb hg
  have h := k _ z.infinity.1.1
  have ht := (hb _).mp (getVal hp z.infinity.1.1)
  refine ⟨_,ht,h.1,fun i hi => ?_⟩
  rw [h.2 _ hi,getMap hg (getVal ht hi)]
  exact e _ (getVal ht hi)

def PairNat (M : Sets.{u}) (p : M.obj) : Prop :=
  (∀ i j, M.mem i M.omega → M.mem j M.omega → M.mem (get M (get M p i) j) M.omega) ∧
  ∀ i j k l, M.mem i M.omega → M.mem j M.omega → M.mem k M.omega → M.mem l M.omega →
    get M (get M p i) j = get M (get M p k) l → i = k ∧ j = l

variable {d : M.obj}

theorem separatedDouble
    (step : ∀ i, M.mem i M.omega → d ◃ (M.succ i) = M.succ (M.succ (d ◃ i))) :
    ∀ j, M.mem j M.omega → ∀ i, M.mem i j → M.mem (M.succ (d ◃ i)) (d ◃ j) := by
  refine induct ⟨.all (.imp (.mem 0 1) (T.mem (.succ (.app 2 0)) (.app 2 1))),
    env d,fun j => by simp [eval,push,env]⟩ (fun _ h => (z.empty_spec _ h).elim) ?_
  intro n hn ih i hi
  rw [step _ hn]
  rcases succMem.mp hi with h|rfl
  · exact succMem.mpr (.inl (succMem.mpr (.inl (ih _ h))))
  exact succMem.mpr (.inr rfl)

theorem pairNatExists : ∃ p, PairNat M p := by
  obtain ⟨B,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨d,hd,_,step⟩ := doubling (M := M)
  have gap := separatedDouble step
  have ne (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega) : M.succ (d ◃ i) ≠ d ◃ j := by
    intro e
    have h : M.mem (d ◃ i) (d ◃ j) := e ▸ succMem.mpr (.inr rfl)
    rcases (omegaOrdinal M).2.2 _ _ hi hj with rfl|k|k
    · exact irreflexive _ h
    · exact irreflexive _ (show M.mem (d ◃ j) (d ◃ j) by
        have t := gap _ hj _ k;rw [e] at t;exact t)
    have v := gap _ hi _ k
    have tr := (natOrdinal (getVal hd hi)).1
    exact irreflexive _ (tr _ (tr _ v _ (succMem.mpr (.inr rfl))) _ h)
  have inj (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega) (e : d ◃ i = d ◃ j) :
      i = j := by
    have asym (x y) (hx : M.mem x M.omega) (k : M.mem y x) (e : d ◃ y = d ◃ x) : False := by
      have v := (natOrdinal (getVal hd hx)).1 _ (gap _ hx _ k) _ (succMem.mpr (.inr rfl))
      rw [e] at v
      exact irreflexive _ v
    rcases (omegaOrdinal M).2.2 _ _ hi hj with h|h|h
    · exact h
    · exact (asym _ _ hj h e).elim
    exact (asym _ _ hi h e.symm).elim
  have dp : DefRel M (fun i y => y = M.succ (d ◃ i)) :=
    ⟨T.eq 0 (.succ (.app 2 1)),env d,fun i y => by simp [eval,push,env]⟩
  obtain ⟨g,hg,e⟩ := makeGraph (a := M.omega) (b := M.omega) dp
    (fun _ h => ⟨_,z.infinity.1.2 _ (getVal hd h),rfl⟩)
    (fun _ _ _ _ _ _ h k => h.trans k.symm)
  obtain ⟨r,hr,h⟩ := trajectories hb hg
  obtain ⟨p,hp,k⟩ := compose hd hr
  have out (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
      M.mem (p ◃ i ◃ j) M.omega := natVal hb (getVal hp hi) hj
  have spec (i) (hi : M.mem i M.omega) : RecSeq M g (d ◃ i) (p ◃ i) := by
    have e' := h _ (getVal hd hi)
    rw [getMap hp hi,k _ hi,getMap hd hi]
    rwa [getMap hr (getVal hd hi),getMap hd hi] at e'
  have recp (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
      p ◃ i ◃ (M.succ j) = M.succ (d ◃ (p ◃ i ◃ j)) := by
    rw [(spec i hi).2 j hj,getMap hg (out _ _ hi hj)]
    exact e _ (out _ _ hi hj)
  refine ⟨p,out,?_⟩
  intro i j k l hi hj hk hl
  let P := fun n => ∀ m, M.mem m M.omega → p ◃ i ◃ n = p ◃ k ◃ m → i = k ∧ n = m
  have dp' : DefPred M P := by
    refine ⟨.all (.imp (.mem 0 2)
      (.imp (T.eq (.app (.app 3 4) 1) (.app (.app 3 5) 0)) (conj (.eq 4 5) (.eq 1 0)))),
      push M.omega (push p (push i (env k))),fun n => ?_⟩
    simp [P,push,env,eval]
  have hh : ∀ n, M.mem n M.omega → P n := by
    refine induct dp' ?_ ?_
    · intro m hm he
      rw [(spec i hi).1] at he
      rcases pred hm with rfl|⟨t,ht,rfl⟩
      · rw [(spec k hk).1] at he
        exact ⟨inj _ _ hi hk he,rfl⟩
      rw [recp k t hk ht] at he
      exact (ne _ _ (out _ _ hk ht) hi he.symm).elim
    intro n hn ih m hm he
    rw [recp i n hi hn] at he
    rcases pred hm with rfl|⟨t,ht,rfl⟩
    · rw [(spec k hk).1] at he
      exact (ne _ _ (out _ _ hi hn) hk he).elim
    rw [recp k t hk ht] at he
    obtain ⟨eq,eq'⟩ := ih t ht (inj _ _ (out _ _ hi hn) (out _ _ hk ht)
      (succEq (getVal hd (out _ _ hi hn)) (getVal hd (out _ _ hk ht)) he))
    exact ⟨eq,congrArg M.succ eq'⟩
  exact hh j hj l hl

end IU611
