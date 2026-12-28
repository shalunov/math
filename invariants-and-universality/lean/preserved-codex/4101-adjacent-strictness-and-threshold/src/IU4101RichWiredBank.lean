import IU4101RichWiredWord
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU16410 IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103 IU4101ADRecoding IU4101FrozenAncestors
open IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative IU4101Fusion
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M K : Model.{u}}
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {s : Setting M} {p : Real M} {A : WiringData (inner p)} {a W : (inner p).obj}


theorem Capture.slot {l r e t k : (inner p).obj} {n : N (inner p)} {b : M.obj}
    (c : Capture s p A a W) (la : l ∈ a) (nr : IU4102.rel A.L l n.v r)
    (re : IU4102.val W r e) (rb : IU4102.val s.W ((inclusion p).i r) b) :
    IU4102.val e t k ↔ maps t (S n).v (inner p).omega ∧ k ∈ (inner p).omega ∧
      IU4102.val b ((inclusion p).i t) ((inclusion p).i k) := by
  rw [c.book.row c.space re la nr]
  constructor
  · rintro ⟨tm,v,rfl,br⟩
    exact ⟨tm,v.ok,(c.branch_word la nr rb tm).mp br⟩
  · rintro ⟨tm,kw,h⟩
    exact ⟨tm,⟨k,kw⟩,rfl,(c.branch_word la nr rb tm).mpr h⟩

theorem Capture.bank (c : Capture s p A a W) :
    PhysicalWordBijections (inner p).omega a A.L W := by
  let J := inclusion p
  refine ⟨fun _ _ _ v v' => unique c.book.graph v v',?_⟩
  intro l n r ell la nr sn
  have nw := rung_mem_omega c.ladder c.space (show RungAt a A.L r n from ⟨l,la,nr⟩)
  let m : N (inner p) := ⟨n,nw⟩
  have em := succEq (inner_zf p) sn (original_succ m)
  subst ell
  have ra := c.ord.1 l la r (ladderRankBelow c.ladder nr)
  obtain ⟨e,re⟩ := total c.book.graph ra
  obtain ⟨b,rb,bg,bo,bi⟩ := c.outer_row (n := m) la nr
  have exact' (t k : (inner p).obj) := c.slot (n := m) (t := t) (k := k) la nr re rb
  refine ⟨e,re,⟨?_,?_⟩,?_,?_⟩
  · intro z ze
    obtain ⟨t,k,eq,h⟩ := (c.book.entries r e z re).mp ze
    have hit := (exact' t k).mp ((c.book.at re).mpr h)
    exact ⟨t,k,hit.1,hit.2.1,(pair_iff _ _ _).mpr eq⟩
  · intro t tm
    obtain ⟨k,tk⟩ := total bg (numeric_up J tm)
    obtain ⟨v,ve⟩ := J.number_surj (⟨k,(typed bg tk).2⟩ : N M)
    have vk : J.i v.v = k := congrArg N.v ve
    subst k
    exact ⟨v.v,fun d => ⟨fun td => J.initial.one d v.v
      (unique bg ((exact' t d).mp td).2.2 tk),
      fun h => h.symm ▸ (exact' t v.v).mpr ⟨tm,v.ok,tk⟩⟩⟩
  · intro k kw
    obtain ⟨u,uk⟩ := bo (J.i k) (J.number ⟨k,kw⟩).ok
    obtain ⟨t,tm,tu⟩ := finite_down J (S m) (typed bg uk).1
    subst u
    exact ⟨t,(exact' t k).mpr ⟨tm,kw,uk⟩⟩
  · intro t u k tk uk
    exact J.initial.one t u (bi _ _ _ ((exact' t k).mp tk).2.2 ((exact' u k).mp uk).2.2)

theorem Capture.branch (c : Capture s p A a W) {l f : (inner p).obj}
    (la : l ∈ a) (ll : IU4102.lim l) (fm : maps f (inner p).omega (inner p).omega)
    (n k : N (inner p)) :
    Branch A l f n k ↔ PhysicalLocation (inner p).omega A.L W l f n.v (rung A.L l n) k.v := by
  obtain ⟨r,nr⟩ := (c.space.omegaSlots l la ll n.v).mpr n.ok
  rw [rung_read c.ladder nr]
  obtain ⟨e,re,_,_,_⟩ := c.bank.slots l n.v r _ la nr (original_succ n)
  have tm := pastMaps fm ((omegaOrd (inner_zf p) (innerOmega p)).1 _ (S n).ok) (word_past f n)
  rw [← branch_prefix tm fm (word_past f n)]
  constructor
  · intro b
    exact ⟨word f n,e,nr,⟨(S n).v,(S n).ok,original_succ n,word_past f n⟩,re,
      (c.book.row c.space re la nr _ _).mpr ⟨tm,k,rfl,b⟩⟩
  · rintro ⟨t,b,_,pt,rb,tk⟩
    have wt := word_exact (inner_zf p) pt
    subst t
    obtain ⟨_,v,eq,h⟩ := (c.book.row c.space rb la nr _ _).mp tk
    exact (N.ext eq).symm ▸ h

end IU4101Rich
