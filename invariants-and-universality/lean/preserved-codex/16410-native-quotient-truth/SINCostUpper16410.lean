import SINCostTriangle16410

/-! Upward closure in the original finite-cardinal fraction order. The
argument genuinely cancels a positive common factor by comparison of
two finite representatives, rather than assuming cancellation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

theorem finite_card_le_total {A B : M.obj} (fa : FiniteSet M A) (fb : FiniteSet M B) :
    M.AtMost A B ∨ M.AtMost B A := by
  obtain ⟨a,ha,ae⟩ := fa
  obtain ⟨b,hb,be⟩ := fb
  rcases M.omega_ord.2.2 _ _ ha hb with e|h|h
  · exact .inl (ZFCModel.trans (small_of_equinum ae) (sym_bound (e.symm ▸ be)))
  · exact .inl (ZFCModel.trans (small_of_equinum ae)
      (ZFCModel.trans (sub_bound (M.omega_ord.2.1 _ hb _ h)) (sym_bound be)))
  · exact .inr (ZFCModel.trans (small_of_equinum be)
      (ZFCModel.trans (sub_bound (M.omega_ord.2.1 _ ha _ h)) (sym_bound ae)))

private theorem strict_before_le {A B C : M.obj} (x : StrictCard M A B) (y : M.AtMost B C) :
    StrictCard M A C := ⟨ZFCModel.trans x.1 y,fun z => x.2 (ZFCModel.trans y z)⟩

theorem strict_product_cancel {A B C P Q : M.obj} (p : M.Product A C P) (q : M.Product B C Q)
    (fa : FiniteSet M A) (fb : FiniteSet M B) (h : StrictCard M P Q) : StrictCard M A B := by
  have notGe : ¬M.AtMost B A := fun bad => h.2 (product_atMost q p bad (M.refl_bound C))
  exact ⟨(finite_card_le_total fa fb).resolve_right notGe,notGe⟩

private theorem positive_member {x : M.obj} (h : x ≠ M.empty) : ∃ i, M.mem i x := by
  apply Classical.byContradiction
  intro p
  apply h
  exact M.laws.ext _ _ fun x => ⟨fun hx => (p ⟨x,hx⟩).elim,
    fun hx => (M.laws.empty_spec _ hx).elim⟩

theorem cost_lt_upper {a b : M.obj} (ha : M.mem a M.omega) (hb : M.mem b M.omega)
    (q r : Radius M) (h : q.le r) (lt : CostLT M a b q.num q.den) :
    CostLT M a b r.num r.den := by
  obtain ⟨P,Q,hP,hQ,lt₀,lt₁⟩ := lt
  obtain ⟨U,V,hU,hV,le⟩ := h
  obtain ⟨A,hA⟩ := M.cartesian P r.den
  obtain ⟨B,hB⟩ := M.cartesian Q r.den
  obtain ⟨B',hB'⟩ := M.cartesian U b
  obtain ⟨C',hC'⟩ := M.cartesian V b
  obtain ⟨X,hX⟩ := M.cartesian a r.den
  obtain ⟨Y,hY⟩ := M.cartesian r.num b
  obtain ⟨X',hX'⟩ := M.cartesian X q.den
  obtain ⟨Y',hY'⟩ := M.cartesian Y q.den
  have ltAB := product_strict_right hA hB (finite_radius_product q.numNat hb hQ)
    ⟨r.den,r.denNat,antisymm (M.refl_bound _) (M.refl_bound _)⟩ (positive_member r.denPos) ⟨lt₀,lt₁⟩
  have bB := product_exchange_middle hQ hU hB hB'
  have aX := product_exchange_middle hP hX hA hX'
  have cY := product_exchange_middle hV hY hC' hY'
  have leBC := product_atMost hB' hC' le (M.refl_bound b)
  have xB := strict_card_transport ltAB aX bB
  have cX := strict_before_le xB (ZFCModel.trans leBC (small_of_equinum cY))
  have endLt := strict_product_cancel hX' hY' (finite_radius_product ha r.denNat hX)
    (finite_radius_product r.numNat hb hY) cX
  exact ⟨X,Y,hX,hY,endLt.1,endLt.2⟩

theorem word_cut_upper (G : GroupCode M) {basis powers x : M.obj} (q r : Radius M) (h : q.le r)
    (s : WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x q.num q.den) :
    WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x r.num r.den := by
  obtain ⟨a,b,ha,hb,nb,w,lt⟩ := s
  exact ⟨a,b,ha,hb,nb,w,cost_lt_upper ha hb q r h lt⟩

theorem symmetric_word_cut_upper (G : GroupCode M) {basis powers x y : M.obj}
    (q r : Radius M) (h : q.le r) (s : SymWordCut G basis powers x y q) :
    SymWordCut G basis powers x y r := ⟨word_cut_upper G q r h s.1,word_cut_upper G q r h s.2⟩

end IU16410.SINMetric

#print axioms IU16410.SINMetric.cost_lt_upper
#print axioms IU16410.SINMetric.symmetric_word_cut_upper
