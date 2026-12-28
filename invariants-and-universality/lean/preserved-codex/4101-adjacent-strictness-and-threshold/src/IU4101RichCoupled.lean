import IU4101RichSeparate
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU16410 IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103 IU4101Sync IU4101ADRecoding IU4101CodedForce
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
variable {I a W L B S C d T P G X g F U D B' S' C' d' T' Q J Y g' F' U' D' e : M.obj}

variable {A : WiringData M} {c V K p q z : M.obj}

theorem Layout.cut (lay : IU4101Rich.Layout A a W)
    (ca : c ∈ a) (sc : IU4102.succ c I) : IU4101Sync.Layout M.omega a I A.L W := by
  refine ⟨succOrd (ordMember lay.ha ca) sc,?_,lay.lad,lay.space,lay.bank⟩
  intro i ii
  rcases (sc i).mp ii with ic|eq
  · exact lay.ha.1 c ca i ic
  · exact eq.symm ▸ ca

/-- Coupling below any rectangle, allowing the original decision tests
on either component and on the product. Only countably many extra
separators are requested. The result concerns the actual chart trace. -/
theorem compared (lay : IU4101Rich.Layout A a W) (ac : IU4101.ChoiceInside M.obj)
    (ca : c ∈ a) (sc : IU4102.succ c I) (idx : Index I e)
    (s : System M.omega I A.L B S C d T P G)
    (t : System M.omega I A.L B' S' C' d' T' Q J)
    (common : ∀ i, i ∈ c → ∃ H, IU4102.val B i H ∧ IU4102.val B' i H)
    (sq : Square P Q G J V K) (pp : p ∈ P) (qq : q ∈ Q) (zp : IU4102.pair z p q)
    {Left Right Extra : Test M} (left : Schedule P G Left)
    (right : Schedule Q J Right) (extra : Schedule V K Extra) :
    ∃ Z X Y g F U D g' F' U' D',
      DirectedFilter V K Z ∧ z ∈ Z ∧ Hits Z Extra ∧ Projects Z X Y ∧
      DirectedFilter P G X ∧ p ∈ X ∧ Hits X Left ∧
      DirectedFilter Q J Y ∧ q ∈ Y ∧ Hits Y Right ∧
      Run M.omega a I A.L W B S C T X g F U D ∧
      Run M.omega a I A.L W B' S' C' T' Y g' F' U' D' ∧
      (∀ i, i ∈ c → PairAgree A a i D D') ∧
      (PairAgree A a c D D' ↔ SameSamples F F' c) ∧
      (∀ H, IU4102.val B c H → IU4102.val B' c H → PairAgree A a c D D') := by
  have cl := lay.cut ca sc
  have l := s.canFill lay.H lay.hw
  have r := t.canFill lay.H lay.hw
  have one := (split_at l r s.collapse.frame e).schedule sq.prod sq.order
  have two := (split_at r l t.collapse.frame e).flip.schedule sq.prod sq.order
  obtain ⟨Z,X,Y,g,F,U,D,g',F',U',D',zf,zZ,hits,pr,xf,px,hx,yf,qy,hy,u,v,_,_,same⟩ :=
    coupled lay.H ac lay.hw cl idx s t sq pp qq zp left right ((one.combine two).combine extra)
  obtain ⟨both,more⟩ := split_hits hits
  obtain ⟨h₁,h₂⟩ := split_hits both
  have sep := split_separates cl.ordI idx s u v (paired_hit pr h₁)
  have rev := split_separates cl.ordI idx t v u (reverse_hit pr h₂)
  have f := realized cl.ordI cl.bound s.rich u
  have g₁ := realized cl.ordI cl.bound t.rich v
  have lower : ∀ i, i ∈ c → SameSamples F F' i := by
    intro i ic
    obtain ⟨H,ih,ih'⟩ := common i ic
    exact same i H ih ih'
  have eq := pair_agree_at_cut lay f g₁ sep rev (succMem sc) lower
  have earlier : ∀ i, i ∈ c → PairAgree A a i D D' := by
    intro i ic
    have ii := cl.ordI.1 c (succMem sc) i ic
    exact (pair_agree_at_cut lay f g₁ sep rev ii
      (fun j ji => lower j ((ordMember lay.ha ca).1 i ic j ji))).mpr (lower i ic)
  exact ⟨Z,X,Y,g,F,U,D,g',F',U',D',zf,zZ,more,pr,xf,px,hx,yf,qy,hy,u,v,earlier,eq,
    fun H h h' => eq.mpr (same c H h h')⟩

theorem cut_common (H : IU4102.ZF M.obj) {Banks R R' : M.obj}
    (b : CutBank c I Banks R B) (b' : CutBank c I Banks R' B')
    (sc : IU4102.succ c I) :
    ∀ i, i ∈ c → ∃ K, IU4102.val B i K ∧ IU4102.val B' i K := by
  intro i ic
  obtain ⟨K,ik⟩ := total b.1 ((sc i).mpr (.inl ic))
  exact ⟨K,ik,(b'.below H ic).mpr ((b.below H ic).mp ik)⟩

end IU4101Rich
