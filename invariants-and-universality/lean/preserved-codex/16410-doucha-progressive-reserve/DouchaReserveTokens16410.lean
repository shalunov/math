import DouchaPivotGoodGraph16410

/-! Literal common-denominator token model for the positive ambient
rounding reserve, with one extra internal finite slot. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 92000000
set_option maxRecDepth 22500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure ReserveTokens (M : ZFCModel.{0}) (old eps total share : Radius M)
    (slots denom original unitTokens newTokens all : M.obj) : Prop where
  denominator : M.mem denom M.omega
  denominatorPositive : denom ≠ M.empty
  oldPositive : original ≠ M.empty
  extraPositive : unitTokens ≠ M.empty
  product : M.Product unitTokens slots newTokens
  tags : Tagged M original newTokens all
  finite : FiniteSet M all
  oldMass : TokenMass M original denom old.num old.den
  totalMass : TokenMass M all denom total.num total.den
  oneMass : TokenMass M unitTokens denom share.num share.den
  uniform : ∃ E, M.Product eps.den slots E ∧ M.Equinum E share.den ∧ share.num = eps.num

private theorem positive_of_mass_num {T D a b : M.obj}
    (D0 : D ≠ M.empty) (ap : a ≠ M.empty) (h : TokenMass M T D a b) : T ≠ M.empty := by
  intro z
  obtain ⟨L,R,l,r,e⟩ := h
  obtain ⟨x,hx⟩ := token_emem (token_positive_product l ap D0)
  obtain ⟨f,F,_,_⟩ := e
  obtain ⟨a,b,ha,hb,k⟩ := (r _).mp (F.2 x hx).1
  exact M.laws.empty_spec _ (z ▸ ha)

theorem reserve_tokens_exists {old eps total : Radius M} {slots : M.obj}
    (fw : M.mem slots M.omega) (fp : slots ≠ M.empty) (sum : old.sum eps total) :
    ∃ (share : Radius M) (D P E V T : M.obj), ReserveTokens M old eps total share slots D P E V T := by
  obtain ⟨k,K,base,E,kw,kK,hK,bw,bp,ef,eM⟩ :=
    two_mass_add_reprice old.denNat old.denPos (.inr (positive_code eps))
  have oM := tape_mass_radius old.den (r:=old) (token_mass_exact_denom (T:=old.num) (D:=old.den) (token_equinum_refl old.num))
  obtain ⟨A,_,af,aM⟩ := tape_mass_change_denom oM (token_finite_nat old.numNat) kw kK hK
  obtain ⟨X,hX⟩ := M.cartesian base slots
  obtain ⟨D,Dw,Xd⟩ := finite_radius_product bw fw hX
  have Dp : D ≠ M.empty := by
    obtain ⟨u,hu⟩ := token_emem (token_positive_product hX bp fp)
    obtain ⟨f,F,_,_⟩ := Xd
    exact nonempty_set (F.2 _ hu).1
  obtain ⟨P,_,pf,pM⟩ := tape_mass_change_denom aM af fw hX Xd
  obtain ⟨V,hV,vf,vM⟩ := tape_mass_change_denom eM ef fw hX Xd
  obtain ⟨T,tf,tg⟩ := finite_tagged_sum pf vf
  have pm : TokenMass M P D old.num old.den := tape_mass_radius_exact pM
  have em : TokenMass M E base eps.num eps.den := tape_mass_radius_exact eM
  have vm : TokenMass M V D eps.num eps.den := tape_mass_radius_exact vM
  have tm := token_mass_cost_add pf vf old.denNat eps.denNat pm vm tg (radius_sum_costSum old eps total sum)
  obtain ⟨J,hJ⟩ := M.cartesian eps.den slots
  obtain ⟨numDen,ndw,je⟩ := finite_radius_product eps.denNat fw hJ
  have nd0 : numDen ≠ M.empty := by
    obtain ⟨v,hv⟩ := token_emem (token_positive_product hJ eps.denPos fp)
    obtain ⟨f,F,_,_⟩ := je
    exact nonempty_set (F.2 _ hv).1
  let share : Radius M := ⟨eps.num,numDen,eps.numNat,ndw,eps.numPos,nd0⟩
  have sm : TokenMass M E D share.num share.den := by
    obtain ⟨L,R,l,r,e⟩ := em
    obtain ⟨ND,hND⟩ := M.cartesian eps.num D
    obtain ⟨ED,hED⟩ := M.cartesian E numDen
    obtain ⟨Ls,hLs⟩ := M.cartesian L slots
    obtain ⟨Rs,hRs⟩ := M.cartesian R slots
    obtain ⟨NX,hNX⟩ := M.cartesian eps.num X
    obtain ⟨EJ,hEJ⟩ := M.cartesian E J
    exact ⟨ND,ED,hND,hED,equinum_transitive (product_equinum hND hNX (token_equinum_refl _) (token_equinum_symm Xd))
      (equinum_transitive (token_equinum_symm (product_associate l hX hLs hNX))
        (equinum_transitive (product_equinum hLs hRs e (token_equinum_refl _))
          (equinum_transitive (product_associate r hJ hRs hEJ)
            (product_equinum hEJ hED (token_equinum_refl _) je))))⟩
  exact ⟨share,D,P,E,V,T,Dw,Dp,positive_of_mass_num Dp old.numPos pm,
    positive_of_mass_num bp eps.numPos em,hV,tg,tf,pm,tm,sm,⟨J,hJ,je,rfl⟩⟩

end IU16410.DouchaMixed
