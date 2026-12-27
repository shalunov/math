import DouchaPivotReplace16410
import SINRadiusSlack16410

/-! Cardinal fractions comparing actual token sets in a common
denominator to a BudgetTape's unnormalized cross-product codes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem token_emem {X : M.obj} (positive : X ≠ M.empty) : ∃ x, M.mem x X := by
  apply Classical.byContradiction
  intro none
  exact positive (M.laws.ext _ _ fun x => ⟨fun h => (none ⟨x,h⟩).elim,fun h => (M.laws.empty_spec _ h).elim⟩)

theorem token_equinum_refl (A : M.obj) : M.Equinum A A :=
  antisymm (M.refl_bound _) (M.refl_bound _)

theorem token_equinum_symm {A B : M.obj} (h : M.Equinum A B) : M.Equinum B A :=
  antisymm (sym_bound h) (small_of_equinum h)

theorem token_finite_nat {A : M.obj} (h : M.mem A M.omega) : FiniteSet M A := ⟨_,h,token_equinum_refl _⟩

theorem token_positive_product {A B X : M.obj} (P : M.Product A B X)
    (a : A ≠ M.empty) (b : B ≠ M.empty) : X ≠ M.empty := by
  obtain ⟨i,ia⟩ := token_emem a
  obtain ⟨j,jb⟩ := token_emem b
  exact nonempty_set ((P _).mpr ⟨i,j,ia,jb,rfl⟩)

def TokenMass (M : ZFCModel.{0}) (T D a b : M.obj) : Prop :=
  ∃ X Y, M.Product a D X ∧ M.Product T b Y ∧ M.Equinum X Y

theorem dTokenMass (M : ZFCModel.{0}) (T denom a b : Nat) :
    M.D (fun e => TokenMass M (e T) (e denom) (e a) (e b)) := by
  unfold TokenMass
  exact D.some (D.some ((D.product M (a+2) (denom+2) 1).both
    ((D.product M (T+2) (b+2) 0).both (D.equi M 1 0))))

theorem token_mass_exact_denom {T D a : M.obj} (eq : M.Equinum a T) :
    TokenMass M T D a D := by
  obtain ⟨X,hX⟩ := M.cartesian a D
  obtain ⟨Y,hY⟩ := M.cartesian T D
  exact ⟨X,Y,hX,hY,product_equinum hX hY eq (token_equinum_refl _)⟩

theorem token_mass_scaled {T D a b m Q P : M.obj}
    (A : M.Product a m P) (B : M.Product b m Q)
    (num : M.Equinum P T) (den : M.Equinum Q D) :
    TokenMass M T D a b := by
  obtain ⟨X,hX⟩ := M.cartesian a D
  obtain ⟨Y,hY⟩ := M.cartesian T b
  obtain ⟨aQ,haQ⟩ := M.cartesian a Q
  obtain ⟨Pb,hPb⟩ := M.cartesian P b
  obtain ⟨ab,hab⟩ := M.cartesian a b
  obtain ⟨abm,habm⟩ := M.cartesian ab m
  have left := product_equinum hX haQ (token_equinum_refl _) (token_equinum_symm den)
  have mid := equinum_transitive (token_equinum_symm (product_associate hab B habm haQ))
    (token_equinum_symm (product_exchange_middle A hab hPb habm))
  exact ⟨X,Y,hX,hY,equinum_transitive left (equinum_transitive mid
    (product_equinum hPb hY num (token_equinum_refl _)))⟩

theorem token_mass_tag {T A P U D : M.obj} {q r s : Radius M}
    (LT : FiniteSet M T) (LA : FiniteSet M A)
    (old : TokenMass M T D q.num q.den) (row : M.Equinum r.num A)
    (sync : r.den = D) (split : Tagged M T A P) (join : M.Equinum P U)
    (add : q.sum r s) : TokenMass M U D s.num s.den := by
  obtain ⟨X,Y,x,y,eq⟩ := old
  obtain ⟨L,R,J,K,l,r',j,hk,num,den⟩ := radius_sum_costSum q r s add
  have l' : M.Product q.num D L := sync ▸ l
  have k' : M.Product q.den D K := sync ▸ hk
  obtain ⟨AQ,hAQ⟩ := M.cartesian A q.den
  have lEq := equinum_transitive (product_equinum l' x (token_equinum_refl _) (token_equinum_refl _)) eq
  have rEq := product_equinum r' hAQ row (token_equinum_refl _)
  obtain ⟨JA,_,hJA⟩ := finite_tagged_sum (finite_product y LT (token_finite_nat q.denNat))
    (finite_product hAQ LA (token_finite_nat q.denNat))
  obtain ⟨PP,hPP⟩ := M.cartesian P q.den
  obtain ⟨Uq,hUq⟩ := M.cartesian U q.den
  have numEq := equinum_transitive (token_equinum_symm num)
    (equinum_transitive (tagged_equinum j hJA lEq rEq)
      (equinum_transitive (token_equinum_symm (tagged_product_distribution split y hAQ hPP hJA))
        (product_equinum hPP hUq join (token_equinum_refl _))))
  obtain ⟨Xd,hXd⟩ := M.cartesian s.num D
  obtain ⟨Yd,hYd⟩ := M.cartesian U s.den
  obtain ⟨UqD,hUqD⟩ := M.cartesian Uq D
  obtain ⟨U_K,hU_K⟩ := M.cartesian U K
  refine ⟨Xd,Yd,hXd,hYd,?_⟩
  exact equinum_transitive (product_equinum hXd hUqD numEq (token_equinum_refl _))
    (equinum_transitive (product_associate hUq k' hUqD hU_K)
      (product_equinum hU_K hYd (token_equinum_refl _) den))

theorem cancel_positive_token_product {A B D P Q : M.obj}
    (a : FiniteSet M A) (b : FiniteSet M B) (d : FiniteSet M D)
    (dp : D ≠ M.empty) (p : M.Product A D P) (q : M.Product B D Q)
    (ineq : M.AtMost P Q) : M.AtMost A B := by
  classical
  by_cases le : M.AtMost A B
  · exact le
  · have rev := (finite_card_le_total a b).resolve_left le
    exact ((product_strict_right q p a d (token_emem dp) ⟨rev,le⟩).2 ineq).elim

theorem token_mass_monotone {T U D : M.obj} {q r : Radius M}
    (d : M.mem D M.omega) (dp : D ≠ M.empty)
    (left : TokenMass M T D q.num q.den) (right : TokenMass M U D r.num r.den)
    (incl : M.AtMost T U) : q.le r := by
  obtain ⟨A,B,a,b,L⟩ := left
  obtain ⟨C,E,c,e,R⟩ := right
  obtain ⟨X,hX⟩ := M.cartesian q.num r.den
  obtain ⟨Y,hY⟩ := M.cartesian r.num q.den
  obtain ⟨XD,hXD⟩ := M.cartesian X D
  obtain ⟨YD,hYD⟩ := M.cartesian Y D
  obtain ⟨AC,hAC⟩ := M.cartesian A r.den
  obtain ⟨CE,hCE⟩ := M.cartesian C q.den
  obtain ⟨BR,hBR⟩ := M.cartesian B r.den
  obtain ⟨EQ,hEQ⟩ := M.cartesian E q.den
  obtain ⟨Ub,hUb⟩ := M.cartesian U q.den
  obtain ⟨UR,hUR⟩ := M.cartesian Ub r.den
  have Aeq := equinum_transitive (product_exchange_middle hX a hXD hAC)
    (product_equinum hAC hBR L (token_equinum_refl _))
  have Beq := equinum_transitive (product_exchange_middle hY c hYD hCE)
    (product_equinum hCE hEQ R (token_equinum_refl _))
  have emb := product_atMost hBR hUR (product_atMost b hUb incl (M.refl_bound _)) (M.refl_bound _)
  have mid := equinum_transitive (product_exchange_middle hUb e hUR hEQ) (token_equinum_symm Beq)
  have lifted := ZFCModel.trans (small_of_equinum Aeq) (ZFCModel.trans emb (small_of_equinum mid))
  exact ⟨X,Y,hX,hY,cancel_positive_token_product
    (finite_radius_product q.numNat r.denNat hX) (finite_radius_product r.numNat q.denNat hY)
    (token_finite_nat d) dp hXD hYD lifted⟩

theorem exact_radius_compare_trans {q r s : Radius M} (qr : q.le r) (rs : r.le s) : q.le s := by
  obtain ⟨A,B,a,b,l⟩ := qr
  obtain ⟨C,D,c,d,h⟩ := rs
  obtain ⟨X,hX⟩ := M.cartesian q.num s.den
  obtain ⟨Y,hY⟩ := M.cartesian s.num q.den
  obtain ⟨A',a'⟩ := M.cartesian A s.den
  obtain ⟨B',b'⟩ := M.cartesian B s.den
  obtain ⟨C',c'⟩ := M.cartesian C q.den
  obtain ⟨D',d'⟩ := M.cartesian D q.den
  obtain ⟨X',x'⟩ := M.cartesian X r.den
  obtain ⟨Y',y'⟩ := M.cartesian Y r.den
  have eqX := product_exchange_middle hX a x' a'
  have eqY := product_exchange_middle d hY d' y'
  have eqMiddle := product_exchange_middle b c b' c'
  have all := ZFCModel.trans (small_of_equinum eqX) (ZFCModel.trans
    (product_atMost a' b' l (M.refl_bound _)) (ZFCModel.trans (small_of_equinum eqMiddle)
    (ZFCModel.trans (product_atMost c' d' h (M.refl_bound _)) (small_of_equinum eqY))))
  exact ⟨X,Y,hX,hY,cancel_positive_token_product (finite_radius_product q.numNat s.denNat hX)
    (finite_radius_product s.numNat q.denNat hY) (token_finite_nat r.denNat) r.denPos x' y' all⟩

end IU16410.DouchaMixed
