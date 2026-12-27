import DouchaAmbientPositivePivot16410
import SINRoundCost16410

/-! General mass arithmetic on the original internal fractions.
Numerators may be empty, while denominators remain real model naturals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 62000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem finite_mass_transfer {A B : M.obj} (e : M.Equinum A B) (f : FiniteSet M B) :
    FiniteSet M A := by
  obtain ⟨n,h,b⟩ := f
  exact ⟨n,h,equinum_transitive e b⟩

theorem token_mass_product_scale {T D a b X Y k : M.obj}
    (h : TokenMass M T D a b) (d : M.Product D k X) (t : M.Product T k Y) :
    TokenMass M Y X a b := by
  obtain ⟨A,B,hA,hB,e⟩ := h
  obtain ⟨L,hL⟩ := M.cartesian a X
  obtain ⟨R,hR⟩ := M.cartesian Y b
  obtain ⟨A',ha⟩ := M.cartesian A k
  obtain ⟨B',hb⟩ := M.cartesian B k
  exact ⟨L,R,hL,hR,equinum_transitive (token_equinum_symm (product_associate hA d ha hL))
    (equinum_transitive (product_equinum ha hb e (token_equinum_refl _))
      (product_exchange_middle hB t hb hR))⟩

theorem token_mass_rebase {T D a b U E : M.obj}
    (h : TokenMass M T D a b) (n : M.Equinum T U) (d : M.Equinum D E) :
    TokenMass M U E a b := by
  obtain ⟨X,Y,x,y,e⟩ := h
  obtain ⟨X',x'⟩ := M.cartesian a E
  obtain ⟨Y',y'⟩ := M.cartesian U b
  exact ⟨X',Y',x',y',equinum_transitive (product_equinum x' x (token_equinum_refl _)
    (token_equinum_symm d)) (equinum_transitive e (product_equinum y y' n (token_equinum_refl _)))⟩

theorem tagged_zero_left {A T : M.obj} (z : Tagged M M.empty A T) : M.Equinum T A := by
  apply tagged_partition_equinum z
  · exact fun x => ⟨Or.inr,fun h => h.elim (fun e => (M.laws.empty_spec x e).elim) id⟩
  · exact fun x h => (M.laws.empty_spec x h).elim

private theorem empty_product {B T : M.obj} (h : M.Product M.empty B T) : T = M.empty := by
  apply M.laws.ext
  intro t
  constructor
  · intro ht
    obtain ⟨a,_,ha,_,_⟩ := (h t).mp ht
    exact (M.laws.empty_spec a ha).elim
  · exact fun ht => (M.laws.empty_spec t ht).elim

theorem token_mass_zero (D : M.obj) : TokenMass M M.empty D M.empty M.one := by
  obtain ⟨X,hX⟩ := M.cartesian M.empty D
  obtain ⟨Y,hY⟩ := M.cartesian M.empty M.one
  exact ⟨X,Y,hX,hY,(empty_product hX).symm ▸ (empty_product hY).symm ▸ token_equinum_refl _⟩

theorem token_mass_zero_numerator {T D b : M.obj}
    (D0 : b ≠ M.empty) (h : TokenMass M T D M.empty b) : T = M.empty := by
  obtain ⟨X,Y,hX,hY,eq⟩ := h
  classical
  apply Classical.byContradiction
  intro nz
  have Y0 := token_positive_product hY nz D0
  have := (token_equinum_symm eq)
  obtain ⟨p,P,_,_⟩ := this
  obtain ⟨y,yY⟩ := token_emem Y0
  exact M.laws.empty_spec _ ((empty_product hX) ▸ (P.2 y yY).1)

theorem token_mass_cost_add {T A U D a b c d e f : M.obj}
    (Tf : FiniteSet M T) (Af : FiniteSet M A) (bw : M.mem b M.omega) (dw : M.mem d M.omega)
    (Tmass : TokenMass M T D a b) (Amass : TokenMass M A D c d)
    (tag : Tagged M T A U) (sum : CostSum M a b c d e f) :
    TokenMass M U D e f := by
  obtain ⟨L,R,J,P,hL,hR,hJ,hP,ne,de⟩ := sum
  obtain ⟨aD,Tb,haD,hTb,ea⟩ := Tmass
  obtain ⟨cD,Ad,hcD,hAd,ec⟩ := Amass
  obtain ⟨LD,hLD⟩ := M.cartesian L D
  obtain ⟨RD,hRD⟩ := M.cartesian R D
  obtain ⟨aDd,haDd⟩ := M.cartesian aD d
  obtain ⟨cDb,hcDb⟩ := M.cartesian cD b
  obtain ⟨Tbd,hTbd⟩ := M.cartesian Tb d
  obtain ⟨Adb,hAdb⟩ := M.cartesian Ad b
  obtain ⟨TP,hTP⟩ := M.cartesian T P
  obtain ⟨AP,hAP⟩ := M.cartesian A P
  obtain ⟨db,hdb⟩ := M.cartesian d b
  obtain ⟨AP',hAP'⟩ := M.cartesian A db
  have li := equinum_transitive (product_exchange_middle hL haD hLD haDd)
    (equinum_transitive (product_equinum haDd hTbd ea (token_equinum_refl _))
      (product_associate hTb hP hTbd hTP))
  have ri := equinum_transitive (product_exchange_middle hR hcD hRD hcDb)
    (equinum_transitive (product_equinum hcDb hAdb ec (token_equinum_refl _))
      (equinum_transitive (product_associate hAd hdb hAdb hAP')
        (product_equinum hAP' hAP (token_equinum_refl _) (token_product_swap hdb hP))))
  have fp := finite_product hP (token_finite_nat bw) (token_finite_nat dw)
  obtain ⟨F,_,hF⟩ := finite_tagged_sum (finite_product hTP Tf fp) (finite_product hAP Af fp)
  obtain ⟨G,_,hG⟩ := finite_tagged_sum
    (finite_mass_transfer li (finite_product hTP Tf fp))
    (finite_mass_transfer ri (finite_product hAP Af fp))
  obtain ⟨JD,hJD⟩ := M.cartesian J D
  obtain ⟨UP,hUP⟩ := M.cartesian U P
  obtain ⟨X,hX⟩ := M.cartesian e D
  obtain ⟨Y,hY⟩ := M.cartesian U f
  refine ⟨X,Y,hX,hY,?_⟩
  exact equinum_transitive (product_equinum hX hJD (token_equinum_symm ne) (token_equinum_refl _))
    (equinum_transitive (tagged_product_distribution hJ hLD hRD hJD hG)
      (equinum_transitive (tagged_equinum hG hF li ri)
        (equinum_transitive (token_equinum_symm (tagged_product_distribution tag hTP hAP hUP hF))
          (product_equinum hUP hY (token_equinum_refl _) de))))

/-- Read a token fraction at the original code, without conflating
zero with a positive Radius. -/
def TapeMass (M : ZFCModel.{0}) (D T x : M.obj) : Prop :=
  ∃ a b, x = M.ordered a b ∧ M.mem a M.omega ∧ M.mem b M.omega ∧
    b ≠ M.empty ∧ TokenMass M T D a b

theorem dTapeMass (M : ZFCModel.{0}) (den T x w z : Nat) :
    M.D (fun e => ∃ a b, e x = M.ordered a b ∧ M.mem a (e w) ∧ M.mem b (e w) ∧
      b ≠ e z ∧ TokenMass M (e T) (e den) a b) := by
  exact D.some (D.some ((D.orderedEq M (x+2) 1 0).both ((D.atom M 1 (w+2)).both
    ((D.atom M 0 (w+2)).both ((D.equal M 0 (z+2)).neg.both (dTokenMass M (T+2) (den+2) 1 0))))))

theorem tape_mass_scale {T D x X Y k : M.obj} (h : TapeMass M D T x)
    (d : M.Product D k X) (t : M.Product T k Y) : TapeMass M X Y x := by
  obtain ⟨a,b,e,aw,bw,b0,m⟩ := h
  exact ⟨a,b,e,aw,bw,b0,token_mass_product_scale m d t⟩

theorem tape_mass_zero (D : M.obj) : TapeMass M D M.empty (M.ordered M.empty M.one) := by
  have w := M.laws.infinity.1
  exact ⟨_,_,rfl,w.1,w.2 _ w.1,M.succ_ne _,token_mass_zero D⟩

theorem tape_mass_budget_step {T A U D x y v : M.obj}
    (Tf : FiniteSet M T) (Af : FiniteSet M A) (hx : TapeMass M D T x) (hy : TapeMass M D A y)
    (tag : Tagged M T A U) (st : BudgetStep M M.omega M.empty M.one x y v) :
    TapeMass M D U v := by
  obtain ⟨a,b,ex,aw,bw,b0,mt⟩ := hx
  obtain ⟨c,d,ey,cw,dw,d0,ma⟩ := hy
  obtain ⟨s,es⟩ := positive_code_radius st.2.1
  refine ⟨_,_,es,s.numNat,s.denNat,s.denPos,?_⟩
  rcases st.2.2 with ⟨xz,vy⟩|⟨a',b',c',d',u',v',ex',ey',ev',rad,add⟩
  · obtain ⟨az,_⟩ := ordered_inj (ex.symm.trans xz)
    have T0 := token_mass_zero_numerator b0 (az ▸ mt)
    obtain ⟨en,ed⟩ := ordered_inj (ey.symm.trans (vy.symm.trans es))
    exact en ▸ ed ▸ token_mass_rebase ma (token_equinum_symm (tagged_zero_left (T0 ▸ tag))) (token_equinum_refl _)
  · obtain ⟨qa,qb⟩ := ordered_inj (ex.symm.trans ex')
    obtain ⟨qc,qd⟩ := ordered_inj (ey.symm.trans ey')
    obtain ⟨qu,qv⟩ := ordered_inj (ev'.symm.trans es)
    have sb : CostSum M a b c d u' v' := by
      rw [qa,qb,qc,qd]
      exact radius_sum_costSum ⟨a',b',rad.1,rad.2.1,rad.2.2.1,rad.2.2.2⟩
        ⟨c',d',qc ▸ cw,qd ▸ dw,(by
          obtain ⟨r,h⟩ := positive_code_radius st.1
          exact ((ordered_inj (ey'.symm.trans h)).1).symm ▸ r.numPos),qd ▸ d0⟩
        ⟨u',v',qu.symm ▸ s.numNat,qv.symm ▸ s.denNat,qu.symm ▸ s.numPos,qv.symm ▸ s.denPos⟩ add
    exact qu ▸ qv ▸ token_mass_cost_add Tf Af bw dw mt ma tag sb

end IU16410.DouchaMixed
