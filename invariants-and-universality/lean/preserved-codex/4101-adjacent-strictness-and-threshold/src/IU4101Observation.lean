import IU4101FiniteSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101Sync
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101CodedForce IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]
variable {w a I L W B Slots g F U D i k n m x : V}

theorem raw_indices (raw : RawAddressData w a D) (test : RawTest D i k n m) :
    i ∈ a ∧ k ∈ w ∧ n ∈ w := by
  obtain ⟨R,u,ir,ku,b⟩ := test
  refine ⟨(typed raw.family ir).1,?_⟩
  rcases b with ⟨z|l,nm⟩|⟨⟨j,s⟩,h⟩
  · have v := typed (raw.base i R ir z) ku
    exact ⟨v.1,(typed v.2 nm).1⟩
  · have v := typed (raw.limit i R ir l) ku
    exact ⟨v.1,(typed v.2 nm).1⟩
  · have v := typed (raw.successor i j R ir s) ku
    exact ⟨v.1,v.2 n h⟩

theorem tail_transfer (H : ZF V) {Y : V} (iy : i ∉ I)
    (pad : TailZero I D) (pad' : TailZero I Y) (raw : RawAddressData w a D)
    (raw' : RawAddressData w a Y) (test : RawTest D i k n m) : RawTest Y i k n m := by
  obtain ⟨ia,kw,nw⟩ := raw_indices raw test
  obtain ⟨R,u,ir,ku,b⟩ := test
  obtain ⟨S,is⟩ := total raw'.family ia
  rcases b with ⟨z|l,nm⟩|⟨s,h⟩
  · obtain ⟨v,kv⟩ := total (raw'.base i S is z) kw
    obtain ⟨t,nt⟩ := total (typed (raw'.base i S is z) kv).2 nw
    have e := emptyEq H ((pad' _ _ _ _ iy is kv).2 (.inl z) _ _ nt)
      ((pad _ _ _ _ iy ir ku).2 (.inl z) _ _ nm)
    exact ⟨S,v,is,kv,.inl ⟨.inl z,e ▸ nt⟩⟩
  · obtain ⟨v,kv⟩ := total (raw'.limit i S is l) kw
    obtain ⟨t,nt⟩ := total (typed (raw'.limit i S is l) kv).2 nw
    have e := emptyEq H ((pad' _ _ _ _ iy is kv).2 (.inr l) _ _ nt)
      ((pad _ _ _ _ iy ir ku).2 (.inr l) _ _ nm)
    exact ⟨S,v,is,kv,.inl ⟨.inr l,e ▸ nt⟩⟩
  · exact ((pad _ _ _ _ iy ir ku).1 s n h).elim

theorem Completion.label (h : Completion w a I L W B Slots g F U D)
    (ii : i ∈ I) (kw : k ∈ w) : ∃ x, rel U i k x := by
  obtain ⟨u,iu⟩ := total h.2.1.1 ii
  obtain ⟨_,_,um⟩ := h.2.1.maps_row h.1 iu
  obtain ⟨x,kx⟩ := total um kw
  exact ⟨x,u,iu,kx⟩

theorem Completion.row_label (h : Completion w a I L W B Slots g F U D)
    {R : V} (v : rel U i k x) (ir : val D i R) :
    ∃ u, val U i u ∧ val u k x ∧ ((void i ∧ BaseVirtual w u R) ∨
      (∃ j t, succ j i ∧ val U j t ∧ MaskVirtual w u t R) ∨
      (lim i ∧ RungRoster w L F i u R)) := by
  obtain ⟨u,iu,kx⟩ := v
  obtain ⟨u',iu',r⟩ := (h.2.2.1 i R (typed h.2.1.1 iu).1).mp ir
  exact ⟨u,iu,kx,unique h.2.1.1 iu' iu ▸ r⟩

theorem Completion.base (h : Completion w a I L W B Slots g F U D)
    (raw : RawAddressData w a D) (ia : i ∈ a) (z : void i)
    (kw : k ∈ w) (v : rel U i k x) :
    ∃ u, graph u (el w) Bits ∧ SupportBits w u x ∧
      ∀ n m, RawTest D i k n m ↔ val u n m := by
  obtain ⟨R,ir⟩ := total raw.family ia
  obtain ⟨u,iu,kx,r⟩ := h.row_label v ir
  rcases r with ⟨_,r⟩|⟨j,_,s,_⟩|⟨l,_⟩
  · obtain ⟨v',kv⟩ := total r.1 kw
    obtain ⟨_,x',kx',vx,sv⟩ := (r.2 k v').mp kv
    obtain ⟨_,_,um⟩ := h.2.1.maps_row h.1 iu
    exact ⟨v',vx,unique um kx' kx ▸ sv,fun _ _ => rawTestDigit raw ir r.1 kv (.inl z)⟩
  · exact (z j (succMem s)).elim
  · exact (l.1 z).elim

theorem Completion.edge (h : Completion w a I L W B Slots g F U D)
    (H : ZF V) (raw : RawAddressData w a D) (ia : i ∈ a)
    {j y : V} (sj : succ j i) (kw : k ∈ w) (nw : n ∈ w)
    (v : rel U i k x) (t : rel U j n y) :
    RawTest D i k n m ↔ y ∈ x := by
  obtain ⟨R,ir⟩ := total raw.family ia
  obtain ⟨u,iu,kx,r⟩ := h.row_label v ir
  rcases r with ⟨z,_⟩|⟨j',f,s,jf,r⟩|⟨l,_⟩
  · exact (z j (succMem sj)).elim
  · have e := predEq H s sj
    subst j'
    obtain ⟨f',jf',ny⟩ := t
    have e := unique h.2.1.1 jf' jf
    subst f'
    obtain ⟨_,_,um⟩ := h.2.1.maps_row h.1 iu
    obtain ⟨_,_,fm⟩ := h.2.1.maps_row h.1 jf
    obtain ⟨v',kv⟩ := total r.1 kw
    obtain ⟨_,x',kx',mask⟩ := (r.2 k v').mp kv
    have e := unique um kx' kx
    subst x'
    refine (rawTestBit raw ir kv sj).trans ((mask n).trans ⟨?_,fun yx => ⟨nw,y,ny,yx⟩⟩)
    rintro ⟨_,y',ny',yx⟩
    exact unique fm ny' ny ▸ yx
  · exact (l.2 ⟨j,sj⟩).elim

theorem Completion.limit (h : Completion w a I L W B Slots g F U D)
    (raw : RawAddressData w a D) (ia : i ∈ a) (li : lim i)
    (kw : k ∈ w) (v : rel U i k x) :
    ∃ u, RungPath w L F i x u ∧ ∀ n m, RawTest D i k n m ↔ val u n m := by
  obtain ⟨R,ir⟩ := total raw.family ia
  obtain ⟨u,iu,kx,r⟩ := h.row_label v ir
  rcases r with ⟨z,_⟩|⟨j,_,s,_⟩|⟨_,r⟩
  · exact (li.1 z).elim
  · exact (li.2 ⟨j,s⟩).elim
  · obtain ⟨v',kv⟩ := total r.1 kw
    obtain ⟨_,x',kx',rv⟩ := (r.2 k v').mp kv
    obtain ⟨_,_,um⟩ := h.2.1.maps_row h.1 iu
    exact ⟨v',unique um kx' kx ▸ rv,fun _ _ => rawTestDigit raw ir r.1 kv (.inr li)⟩

end IU4101Sync
