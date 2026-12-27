import LeftContraction1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

theorem flip_bound {A B P Q : M.obj} (p : M.Product A B P) (q : M.Product B A Q) :
    M.AtMost P Q := by
  obtain ⟨r,h⟩ := M.relate P Q (M.env P)
    (fun s => ∃ a b, s 0 = M.ordered a b ∧ s 1 = M.ordered b a) (by sets16410)
  change M.Rel P Q r (fun x y => ∃ a b, x = M.ordered a b ∧ y = M.ordered b a) at h
  apply disjoint_codes h
  · intro x hx
    obtain ⟨a,b,ha,hb,rfl⟩ := (p _).mp hx
    exact ⟨_,(q _).mpr ⟨b,a,hb,ha,rfl⟩,a,b,rfl,rfl⟩
  · rintro x z y _ _ _ ⟨a,b,rfl,rfl⟩ ⟨c,d,rfl,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rfl

/-- Swap tagged numerator blocks and transpose the denominator. -/
theorem reverse_sum {q r s : Radius M} (h : q.sum r s) : r.sum q s := by
  obtain ⟨A,B,C,P,a,b,c,p,u,v⟩ := h
  obtain ⟨E,_,e⟩ := finite_tagged_sum (finite_radius_product r.numNat q.denNat b)
    (finite_radius_product q.numNat r.denNat a)
  obtain ⟨Q,t⟩ := M.cartesian r.den q.den
  exact ⟨B,A,E,Q,b,a,e,t,equinum_transitive (tagged_swap_card e c) u,
    equinum_transitive (antisymm (flip_bound t p) (flip_bound p t)) v⟩

/-- Reverse the order of the two paths in the second half of the cut.
    This avoids every invocation of right invariance. -/
theorem left_triangle {b p x y z : M.obj} {q r s : Radius M}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (hz : M.mem z G.carrier)
    (h : q.sum r s) (xy : SymWordCut G b p x y q) (yz : SymWordCut G b p y z r) :
    SymWordCut G b p x z s := by
  have along := word_cut_mul G q r s h xy.1 yz.1
  have back := word_cut_mul G r q s (reverse_sum h) yz.2 xy.2
  rw [difference_chain G hx hy hz] at along
  rw [difference_chain G hz hy hx] at back
  exact ⟨along,back⟩

theorem one_index {i : M.obj} (hi : M.mem i M.one) : i = M.empty :=
  ((M.mem_succ _ _).mp hi).resolve_left (M.laws.empty_spec _)

theorem const_word {x X : M.obj} (hx : M.mem x X) :
    ∃ f, M.Map f M.one X ∧ ∀ j, M.mem j M.one → M.app f j = x := by
  obtain ⟨r,h⟩ := M.relate M.one X (M.env x) (fun s => s 1 = s 2) (by sets16410)
  exact ZFCModel.select h (fun _ _ => ⟨x,hx,rfl⟩)

variable {b p : M.obj}
theorem one_edge (B : LeftBasis G t b) (D : DyadicDenominators M p)
    {i x : M.obj} (hi : M.mem i M.omega) (hx : M.mem x G.carrier)
    (edge : M.mem x (M.app b i)) {q : Radius M} (lt : ¬q.le (dyadicRadius D i hi)) :
    WordCut M M.empty M.omega G.carrier G.mul G.id b p x q.num q.den := by
  obtain ⟨l,ml,L⟩ := const_word hx
  obtain ⟨v,mv,V⟩ := const_word hi
  have one : M.mem M.one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
  have zero : M.mem M.empty M.one := (M.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨f,mf,_⟩ := M.refl_bound M.one
  have full (j k) (hj : M.mem j M.one) (hk : M.mem k M.one) : M.atPair f j k := by
    have e : M.app f j = k := (one_index (mf.2 _ hj).1).trans (one_index hk).symm
    exact e ▸ (mf.2 _ hj).2
  obtain ⟨u,scan⟩ := word_scan_exists G one ml
  have endAt : M.app u M.one = x := by
    change M.app u (M.succ M.empty) = x
    rw [scan.step _ zero,scan.start,L _ zero]
    exact (G.unit_law _ hx).1
  have ev : WordValue G l M.one x := ⟨u,scan,endAt ▸
    (scan.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2⟩
  refine ⟨M.one,_,one,(D.map.2 _ hi).1,dyadic_positive D hi,⟨M.one,l,v,f,one,ml,mv,
    (raw_word_value G one ml).mpr ev,?_,?_⟩,
    cost_lt_of_radius_lt _ _ ((radius_le_total _ _).resolve_left lt) lt⟩
  · intro j a k U hj ja jk ku
    rw [← map_at ml ja,L _ hj,← map_at B.map ku,← map_at mv jk,V _ hj]
    exact edge
  · refine ⟨fun _ _ e => pair_domain mf e,fun j hj =>
      ⟨_,zero,full _ _ zero hj,fun _ h _ => one_index h⟩,?_⟩
    intro j k d hj jk kd
    obtain ⟨P,hP⟩ := M.cartesian M.one d
    have e : M.app p i = d := by
      rw [← V j hj,map_at mv jk,map_at D.map kd]
    exact ⟨M.one,P,fun a => ⟨fun h => ⟨h,full j a hj h⟩,And.left⟩,hP,
      e.symm ▸ singleton_product_cardinal hP⟩

theorem finite_bound (D : DyadicDenominators M p) :
    ¬(twoRadius M).le (dyadicRadius D _ M.laws.infinity.1.1) := by
  rintro ⟨P,Q,hp,hq,le⟩
  change M.Product M.two (M.app p M.empty) P at hp
  rw [D.first] at hp
  obtain ⟨T,t⟩ := M.cartesian M.one M.two
  have fromTwo := ZFCModel.trans (sym_bound (singleton_product_cardinal t)) (flip_bound t hp)
  have one : M.mem M.one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
  exact smaller (M.finite_card (M.laws.infinity.1.2 _ one))
    ((M.mem_succ _ _).mpr (.inr rfl))
    (ZFCModel.trans fromTwo (ZFCModel.trans le (small_of_equinum (singleton_product_cardinal hq))))

end IU1796.Ground
