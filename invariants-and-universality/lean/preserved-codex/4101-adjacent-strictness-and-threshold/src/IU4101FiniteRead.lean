import IU4101Observation
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU4102 IU4103 IU4103.Form IU4102.Native IU4101CodedForce IU4101InternalCollapse
universe u
variable {V : Type u} [Membership V V]
variable {w a I L W B Slots A T X g F U D P G d : V}

theorem Run.secure (run : Run w a I L W B Slots A T X g F U D)
    (H : ZF V) (hw : omega w) (sys : System w I L B Slots A d T P G)
    (lay : Layout w a I L W) (fil : DirectedFilter P G X)
    (live : ∃ p, p ∈ X) (i k n m : V) :
    Stable w a I L W B Slots X (fun _ _ Y => RawAddressData w a Y →
      (RawTest D i k n m ↔ RawTest Y i k n m)) := by
  classical
  obtain ⟨p,px⟩ := live
  have comp : Completion w a I L W B Slots g F U D :=
    ⟨run.bank,run.physical,run.rows,run.pad⟩
  by_cases ind : i ∈ a ∧ k ∈ w ∧ n ∈ w
  case neg =>
    exact ⟨p,px,fun _ _ _ _ _ _ ry =>
      ⟨fun r => (ind (raw_indices run.raw r)).elim,fun r => (ind (raw_indices ry r)).elim⟩⟩
  obtain ⟨ia,kw,nw⟩ := ind
  by_cases ii : i ∈ I
  case neg =>
    exact ⟨p,px,fun _ _ _ _ _ c ry =>
      ⟨tail_transfer H ii run.pad c.2.2.2 run.raw ry,tail_transfer H ii c.2.2.2 run.pad ry run.raw⟩⟩
  obtain ⟨x,u,iu,kx⟩ := comp.label ii kw
  have lab : rel U i k x := ⟨u,iu,kx⟩
  have fix := run.fixed_address sys.slots lay.space lay.bank iu kx
  by_cases zi : void i
  · obtain ⟨b,gb,sb,test⟩ := comp.base run.raw ia zi kw lab
    obtain ⟨q,qx,get⟩ := fix
    refine ⟨q,qx,?_⟩
    intro t E V' Y qt c ry
    obtain ⟨b',gb',sb',test'⟩ := c.base ry ia zi kw (get t E V' Y qt c)
    have e := (bitSupportExact H gb gb' sb sb').mp rfl
    subst b'
    exact (test n m).trans (test' n m).symm
  by_cases sc : ∃ j, succ j i
  · obtain ⟨j,sj⟩ := sc
    obtain ⟨y,v,jv,ny⟩ := comp.label (lay.ordI.1 i ii j (succMem sj)) nw
    have fix' := run.fixed_address sys.slots lay.space lay.bank jv ny
    obtain ⟨q,qx,both⟩ := fix.and fix' sys fil
    refine ⟨q,qx,?_⟩
    intro t E V' Y qt c ry
    obtain ⟨v₁,v₂⟩ := both t E V' Y qt c
    exact (comp.edge H run.raw ia sj kw nw lab ⟨v,jv,ny⟩).trans
      (c.edge H ry ia sj kw nw v₁ v₂).symm
  have li : lim i := ⟨zi,sc⟩
  obtain ⟨b,rb,test⟩ := comp.limit run.raw ia li kw lab
  obtain ⟨l,nl⟩ := total rb.1 nw
  obtain ⟨_,j,f,y,nj,jf,ny,first⟩ := (rb.2 n l).mp nl
  have fix' := run.fixed_first H hw sys fil jf first
  obtain ⟨q,qx,both⟩ := fix.and fix' sys fil
  refine ⟨q,qx,?_⟩
  intro t E V' Y qt c ry
  obtain ⟨v,f',jf',hit⟩ := both t E V' Y qt c
  obtain ⟨b',rb',test'⟩ := c.limit ry ia li kw v
  have nl' := (rb'.2 n l).mpr ⟨nw,j,f',y,nj,jf',ny,hit⟩
  exact (test n m).trans (Iff.trans
    ⟨fun h : val b n m => unique rb.1 nl h ▸ nl',fun h : val b' n m => unique rb'.1 nl' h ▸ nl⟩ (test' n m).symm)

theorem Run.raw_stable (run : Run w a I L W B Slots A T X g F U D)
    (H : ZF V) (hw : omega w) (sys : System w I L B Slots A d T P G)
    (lay : Layout w a I L W) (fil : DirectedFilter P G X)
    (live : ∃ p, p ∈ X) {Y R : V}
    (raw : ∀ y, y ∈ Y ↔ RawAddressData w a y)
    (read : ∀ p y, val R p y ↔ Extension w a I L W B Slots P Y p y) :
    ∀ i k n m, ∃ p, p ∈ X ∧ ∀ y, val R p y → (RawTest D i k n m ↔ RawTest y i k n m) := by
  intro i k n m
  obtain ⟨p,px,secure⟩ := run.secure H hw sys lay fil live i k n m
  refine ⟨p,px,?_⟩
  intro y py
  obtain ⟨_,yy,t,E,V',pt,c⟩ := (read p y).mp py
  exact secure t E V' y pt c ((raw y).mp yy)

#print axioms Run.raw_stable
end IU4101Sync
