import DouchaAmbientCrossBalance16410

/-! Order and strict slack for the already proved same-model cross
balance. No metric lower-bound or new tree law is involved. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 87000000
set_option maxRecDepth 20000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem token_mass_reflect_order {T U D : M.obj} {q r : Radius M}
    (fT : FiniteSet M T) (fU : FiniteSet M U)
    (left : TokenMass M T D q.num q.den) (right : TokenMass M U D r.num r.den)
    (h : q.le r) : M.AtMost T U := by
  obtain ⟨A,B,a,b,L⟩ := left
  obtain ⟨C,E,c,e,R⟩ := right
  obtain ⟨X,Y,hX,hY,xy⟩ := h
  obtain ⟨XD,hXD⟩ := M.cartesian X D
  obtain ⟨YD,hYD⟩ := M.cartesian Y D
  obtain ⟨AC,hAC⟩ := M.cartesian A r.den
  obtain ⟨CE,hCE⟩ := M.cartesian C q.den
  obtain ⟨BR,hBR⟩ := M.cartesian B r.den
  obtain ⟨EQ,hEQ⟩ := M.cartesian E q.den
  obtain ⟨P,hP⟩ := M.cartesian q.den r.den
  obtain ⟨TU,hTU⟩ := M.cartesian T P
  obtain ⟨UV,hUV⟩ := M.cartesian U P
  obtain ⟨PP,hPP⟩ := M.cartesian r.den q.den
  obtain ⟨UV',hUV'⟩ := M.cartesian U PP
  have ea := equinum_transitive (product_exchange_middle hX a hXD hAC)
    (equinum_transitive (product_equinum hAC hBR L (token_equinum_refl _))
      (product_associate b hP hBR hTU))
  have eb := equinum_transitive (product_exchange_middle hY c hYD hCE)
    (equinum_transitive (product_equinum hCE hEQ R (token_equinum_refl _))
      (equinum_transitive (product_associate e hPP hEQ hUV')
        (product_equinum hUV' hUV (token_equinum_refl _) (token_product_swap hPP hP))))
  exact cancel_positive_token_product fT fU
    (finite_product hP (token_finite_nat q.denNat) (token_finite_nat r.denNat))
    (token_positive_product hP q.denPos r.denPos) hTU hUV
    (ZFCModel.trans (sym_bound ea) (ZFCModel.trans (product_atMost hXD hYD xy (M.refl_bound _))
      (small_of_equinum eb)))

theorem tape_mass_radius_exact {D T : M.obj} {r : Radius M}
    (h : TapeMass M D T (M.ordered r.num r.den)) : TokenMass M T D r.num r.den := by
  obtain ⟨a,b,e,_,_,_,h⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact h

theorem tape_mass_radius (D : M.obj) {r : Radius M} {T : M.obj}
    (h : TokenMass M T D r.num r.den) : TapeMass M D T (M.ordered r.num r.den) :=
  ⟨_,_,rfl,r.numNat,r.denNat,r.denPos,h⟩

theorem tagged_cancel_common_right {A B C P Q : M.obj}
    (fa : FiniteSet M A) (fb : FiniteSet M B) (fc : FiniteSet M C)
    (p : Tagged M A C P) (q : Tagged M B C Q) (ineq : M.AtMost P Q) : M.AtMost A B := by
  classical
  by_cases le : M.AtMost A B
  · exact le
  · exact ((tagged_strict_left q p fa fc ⟨(finite_card_le_total fa fb).resolve_left le,le⟩
      (M.refl_bound _)).2 ineq).elim

theorem radius_sum_strict_left {q eps s : Radius M} (sum : q.sum eps s) : q.le s ∧ ¬s.le q := by
  obtain ⟨D,hD⟩ := M.cartesian q.den eps.den
  obtain ⟨K,Kw,Ke⟩ := finite_radius_product q.denNat eps.denNat hD
  have K0 : K ≠ M.empty := by
    obtain ⟨z,hz⟩ := token_emem (token_positive_product hD q.denPos eps.denPos)
    obtain ⟨g,G,_,_⟩ := Ke
    exact nonempty_set (G.2 z hz).1
  obtain ⟨T,hT⟩ := M.cartesian q.num eps.den
  obtain ⟨E,hE⟩ := M.cartesian eps.num q.den
  obtain ⟨ED,hED⟩ := M.cartesian eps.den q.den
  have fT := finite_product hT (token_finite_nat q.numNat) (token_finite_nat eps.denNat)
  have fE := finite_product hE (token_finite_nat eps.numNat) (token_finite_nat q.denNat)
  have qM := token_mass_scaled hT hD (token_equinum_refl _) Ke
  have eM := token_mass_scaled hE hED (token_equinum_refl _) (equinum_transitive (token_product_swap hED hD) Ke)
  obtain ⟨V,fV,hV⟩ := finite_tagged_sum fT fE
  have sM := token_mass_cost_add fT fE q.denNat eps.denNat qM eM hV (radius_sum_costSum q eps s sum)
  obtain ⟨V',_,hV'⟩ := finite_tagged_sum fE fT
  obtain ⟨Z,_,hZ⟩ := finite_tagged_sum (token_finite_nat M.laws.infinity.1.1) fT
  have iso := tagged_zero_left hZ
  have swap := tagged_swap_card hV' hV
  have zE : StrictCard M M.empty E := ⟨sub_bound (fun x hx => (M.laws.empty_spec x hx).elim),
    fun bad => by
      obtain ⟨x,hx⟩ := token_emem (token_positive_product hE eps.numPos q.denPos)
      obtain ⟨g,G,_⟩ := bad
      exact M.laws.empty_spec _ (G.2 x hx).1⟩
  have zs := tagged_strict_left hZ hV' fE fT zE (M.refl_bound T)
  have ts := strict_card_transport zs iso swap
  exact ⟨token_mass_monotone Kw K0 qM sM ts.1,fun bad => ts.2 (token_mass_reflect_order fV fT sM qM bad)⟩

/-- Actual common token witnesses convert cross-balance and selected
slack to an inequality on the entire ambient budget. -/
theorem cross_balance_upper {newA oldA newS oldS eps topA topS : Radius M}
    (h : CommonMassBalance M (M.ordered newA.num newA.den) (M.ordered oldS.num oldS.den)
      (M.ordered oldA.num oldA.den) (M.ordered newS.num newS.den))
    (aSum : oldA.sum eps topA) (sSum : oldS.sum eps topS) (sLe : newS.le topS) :
    newA.le topA := by
  obtain ⟨D,A,B,C,E,P,Q,Dw,D0,fa,fb,fc,fe,a,b,c,e,pp,qq,eq⟩ := h
  obtain ⟨k,U,K,Z,kw,hU,UK,Kw,K0,fZ,z⟩ :=
    two_mass_add_reprice Dw D0 (.inr (positive_code eps))
  obtain ⟨A',B',C',E',P',Q',fa',fb',fc',fe',a',b',c',e',pp',qq',eq'⟩ :=
    mass_balance_change_denom kw hU UK fa fb fc fe a b c e pp qq eq
  obtain ⟨BS,fBS,hBS⟩ := finite_tagged_sum fb' fZ
  obtain ⟨CA,fCA,hCA⟩ := finite_tagged_sum fc' fZ
  have zm := tape_mass_radius_exact z
  have beta := token_mass_cost_add fb' fZ oldS.denNat eps.denNat (tape_mass_radius_exact b') zm hBS
    (radius_sum_costSum oldS eps topS sSum)
  have alpha := token_mass_cost_add fc' fZ oldA.denNat eps.denNat (tape_mass_radius_exact c') zm hCA
    (radius_sum_costSum oldA eps topA aSum)
  have sub := token_mass_reflect_order fe' fBS (tape_mass_radius_exact e') beta sLe
  obtain ⟨C_BS,_,cc⟩ := finite_tagged_sum fc' fBS
  obtain ⟨CA_B,_,cb⟩ := finite_tagged_sum fCA fb'
  obtain ⟨ZB,fZB,hZB⟩ := finite_tagged_sum fZ fb'
  obtain ⟨C_ZB,_,cz⟩ := finite_tagged_sum fc' fZB
  have shape := equinum_transitive (tagged_equinum cc cz (token_equinum_refl _) (tagged_swap_card hBS hZB))
    (token_equinum_symm (tagged_reassociate hCA hZB cb cz))
  have wide := ZFCModel.trans (small_of_equinum eq')
    (ZFCModel.trans (tagged_atMost qq' cc (M.refl_bound _) sub) (small_of_equinum shape))
  exact token_mass_monotone Kw K0 (tape_mass_radius_exact a') alpha
    (tagged_cancel_common_right fa' fCA fb' pp' cb wide)

end IU16410.DouchaMixed
