import SINCostShapes16410
import SINSymCut16410

/-! Strict sum arithmetic on the literal internal cost representation,
and the triangle clause for the actual symmetric weighted-word cut.
No reverse contraction or rounding is asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7500000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem esymm {a b : M.obj} (h : M.Equinum a b) : M.Equinum b a :=
  antisymm (sym_bound h) (small_of_equinum h)

private theorem mem_nonzero {x : M.obj} (h : x ≠ M.empty) : ∃ i, M.mem i x := by
  apply Classical.byContradiction
  intro p
  apply h
  exact M.laws.ext _ _ fun x => ⟨fun hx => (p ⟨x,hx⟩).elim,
    fun hx => (M.laws.empty_spec _ hx).elim⟩

/-- Strict sum comparison for two actual nonnegative chain costs,
compared with the literal positive radius sum in the original ABI. -/
theorem cost_lt_add {a b c d e f : M.obj} (q r s : Radius M)
    (hb : M.mem b M.omega) (hd : M.mem d M.omega) (hdpos : d ≠ M.empty)
    (merge : CostSum M a b c d e f) (sum : q.sum r s)
    (x : CostLT M a b q.num q.den) (y : CostLT M c d r.num r.den) :
    CostLT M e f s.num s.den := by
  obtain ⟨L,R,T,P,hL,hR,hT,hP,eT,eP⟩ := merge
  obtain ⟨U,V,S,W,hU,hV,hS,hW,eS,eW⟩ := radius_sum_costSum q r s sum
  obtain ⟨X0,X1,hX0,hX1,lx,nx⟩ := x
  obtain ⟨Y0,Y1,hY0,hY1,ly,_⟩ := y
  obtain ⟨K,hK⟩ := M.cartesian d r.den
  obtain ⟨J,hJ⟩ := M.cartesian b q.den
  have fX1 := finite_radius_product q.numNat hb hX1
  have fY1 := finite_radius_product r.numNat hd hY1
  have fK := finite_radius_product hd r.denNat hK
  have fJ := finite_radius_product hb q.denNat hJ
  obtain ⟨u,hu⟩ := mem_nonzero hdpos
  obtain ⟨v,hv⟩ := mem_nonzero r.denPos
  have nonK : ∃ x, M.mem x K := ⟨_,(hK _).mpr ⟨u,v,hu,hv,rfl⟩⟩
  obtain ⟨A0,hA0⟩ := M.cartesian X0 K
  obtain ⟨A1,hA1⟩ := M.cartesian X1 K
  obtain ⟨B0,hB0⟩ := M.cartesian Y0 J
  obtain ⟨B1,hB1⟩ := M.cartesian Y1 J
  have ltA := product_strict_right hA0 hA1 fX1 fK nonK ⟨lx,nx⟩
  have leB := product_atMost hB0 hB1 ly (M.refl_bound J)
  have fA1 := finite_product hA1 fX1 fK
  have fB1 := finite_product hB1 fY1 fJ
  obtain ⟨Lw,hLw⟩ := M.cartesian L W
  obtain ⟨Rw,hRw⟩ := M.cartesian R W
  obtain ⟨Up,hUp⟩ := M.cartesian U P
  obtain ⟨Vp,hVp⟩ := M.cartesian V P
  obtain ⟨VB,hVB⟩ := M.cartesian r.num b
  obtain ⟨VD,hVD⟩ := M.cartesian q.den d
  obtain ⟨I,hI⟩ := M.cartesian VB VD
  have qL := quad_interleave hL hW hX0 hK hLw hA0
  have qR := quad_cross hR hW hY0 hJ hRw hB0
  have qU := esymm (quad_cross hX1 hK hU hP hA1 hUp)
  have qV := equinum_transitive (quad_interleave hV hP hVB hVD hVp hI)
    (quad_cross hVB hVD hY1 hJ hI hB1)
  -- Each comparison component is finite from its checked isomorphism,
  -- or its actual injection into the finite larger component.
  have fA0 : FiniteSet M A0 := by
    obtain ⟨n,hn,eq⟩ := fA1
    exact finite_of_le (ZFCModel.trans ltA.1 (small_of_equinum eq)) hn
  have fB0 : FiniteSet M B0 := by
    obtain ⟨n,hn,eq⟩ := fB1
    exact finite_of_le (ZFCModel.trans leB (small_of_equinum eq)) hn
  have pull {A B : M.obj} (eq : M.Equinum A B) (h : FiniteSet M B) : FiniteSet M A := by
    obtain ⟨n,hn,nB⟩ := h
    exact ⟨n,hn,equinum_transitive eq nB⟩
  obtain ⟨TL,_,hTL⟩ := finite_tagged_sum (pull qL fA0) (pull qR fB0)
  obtain ⟨TR,_,hTR⟩ := finite_tagged_sum (pull qU fA1) (pull qV fB1)
  obtain ⟨TA,_,hTA⟩ := finite_tagged_sum fA0 fB0
  obtain ⟨TB,_,hTB⟩ := finite_tagged_sum fA1 fB1
  have taggedLt := tagged_strict_left hTA hTB fA1 fB1 ltA leB
  have eTL := tagged_equinum hTA hTL (esymm qL) (esymm qR)
  have eTR := tagged_equinum hTB hTR (esymm qU) (esymm qV)
  obtain ⟨CX,hCX⟩ := M.cartesian T W
  obtain ⟨CY,hCY⟩ := M.cartesian S P
  obtain ⟨PX,hPX⟩ := M.cartesian e s.den
  obtain ⟨PY,hPY⟩ := M.cartesian s.num f
  have ex := equinum_transitive (esymm (tagged_product_distribution hT hLw hRw hCX hTL))
    (product_equinum hCX hPX eT eW)
  have ey := equinum_transitive (esymm (tagged_product_distribution hS hUp hVp hCY hTR))
    (product_equinum hCY hPY eS eP)
  have endLt := strict_card_transport taggedLt (equinum_transitive eTL ex) (equinum_transitive eTR ey)
  exact ⟨PX,PY,hPX,hPY,endLt.1,endLt.2⟩

theorem word_cut_mul (G : GroupCode M) {basis powers x y : M.obj}
    (q r s : Radius M) (sum : q.sum r s)
    (X : WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x q.num q.den)
    (Y : WordCut M M.empty M.omega G.carrier G.mul G.id basis powers y r.num r.den) :
    WordCut M M.empty M.omega G.carrier G.mul G.id basis powers (G.prod x y) s.num s.den := by
  obtain ⟨a,b,ha,hb,bp,w,x⟩ := X
  obtain ⟨c,d,hc,hd,dp,v,y⟩ := Y
  obtain ⟨e,f,he,hf,fp,h,wv⟩ := weighted_word_sum G ha hb hc hd bp dp w v
  exact ⟨e,f,he,hf,fp,wv,cost_lt_add q r s hb hd dp h sum x y⟩

private theorem conjugate_reverse (G : GroupCode M) {a b : M.obj}
    (ha : M.mem a G.carrier) (hb : M.mem b G.carrier) :
    conjugate G b (G.prod a b) = G.prod b a := by
  unfold conjugate
  have assoc : G.prod b (G.prod a b) = G.prod (G.prod b a) b := (G.assoc b a b hb ha hb).symm
  have assoc' : G.prod (G.prod (G.prod b a) b) (G.inverse b) =
      G.prod (G.prod b a) (G.prod b (G.inverse b)) :=
    G.assoc _ _ _ (product_mem G hb ha) hb (inverse_mem G hb)
  have inv : G.prod b (G.inverse b) = G.id := (G.inv_law b hb).2
  have unit : G.prod (G.prod b a) G.id = G.prod b a := (G.unit_law _ (product_mem G hb ha)).2
  rw [assoc,assoc',inv,unit]

theorem symmetric_word_cut_triangle (G : GroupCode M) {t basis powers x y z : M.obj}
    (B : NormalCubeBasis G t basis)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (hz : M.mem z G.carrier)
    (q r s : Radius M) (sum : q.sum r s)
    (X : SymWordCut G basis powers x y q) (Y : SymWordCut G basis powers y z r) :
    SymWordCut G basis powers x z s := by
  have fwd := word_cut_mul G q r s sum X.1 Y.1
  have rev := word_cut_mul G q r s sum X.2 Y.2
  have h1 : M.mem (difference G y x) G.carrier := product_mem G (inverse_mem G hy) hx
  have h2 : M.mem (difference G z y) G.carrier := product_mem G (inverse_mem G hz) hy
  have reversed := (word_cut_conjugate G B h2 (product_mem G h1 h2) s).mp rev
  rw [conjugate_reverse G h1 h2,difference_chain G hz hy hx] at reversed
  exact ⟨difference_chain G hx hy hz ▸ fwd,reversed⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.cost_lt_add
#print axioms IU16410.SINMetric.word_cut_mul
#print axioms IU16410.SINMetric.symmetric_word_cut_triangle
