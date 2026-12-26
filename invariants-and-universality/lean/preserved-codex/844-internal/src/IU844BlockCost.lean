import IU844Update
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n r h m p : Num A} {b R Y : M}
set_option maxHeartbeats 31000000
set_option maxRecDepth 8500

def Plan (Y R i k : M) : Prop :=
  ∃ p U, Maps p i Y ∧ Tokens R i p U ∧ Equip k U

theorem FO.plan (Y R : M) : Internal₂ (Plan Y R) := by
  intro α i k hi hk
  unfold Plan
  repeat' first | apply FO.maps | apply FO.tokens | apply FO.equip | in_step

noncomputable def spanCount (n : Num A) : Num A :=
  (denominator n + denominator n) + (denominator n + denominator n)

theorem spanPos (n : Num A) : 0 < spanCount n := by
  have h : 0 < denominator n := pow2_pos _
  exact add_pos (add_pos h h) (add_pos h h)

theorem Plan.step (pl : Plan Y R i.val k.val) (tb : Two b)
    (ne : InhabitedSet R) (no : ¬ MatrixOffer A.w b n.val Y R) (h : Num A) :
    ∃ m : Num A, Plan Y R (i+1).val m.val ∧
      (spanCount n + h + 1)*m ≤ (spanCount n+h)*(k+k) := by
  obtain ⟨p,U,mp,tu,su⟩ := pl
  obtain ⟨y,V,yy,loss,j,sj,le⟩ := tu.advantage (i := i) (k := k) (n := n) su tb ne no
  obtain ⟨f,mf,eq,fy⟩ := A.zf.append mp (Num.succ i) yy
  obtain ⟨W,tw,m,sm,balance⟩ := tu.update (i := i) (k := k) su loss sj mf eq.symm fy
  refine ⟨m,⟨f,W,mf,tw,sm⟩,?_⟩
  have mm : m ≤ k+k := (Num.self_le _ j).trans balance.le
  have mq : m ≤ spanCount n*j := by
    unfold spanCount
    rw [add_mul]
    exact mm.trans (add_le_add le le)
  rw [← balance,mul_add,add_mul _ 1,one_mul]
  exact add_le_add_right (mq.trans (mul_le_mul_of_nonneg_right (Num.self_le _ _) (Num.nonneg _))) _

def Growth (w B k j m : M) : Prop :=
  ∃ a v x y t, a ∈ᵐ w ∧ v ∈ᵐ w ∧ x ∈ᵐ w ∧ y ∈ᵐ w ∧ t ∈ᵐ w ∧
    NAdd B j a ∧ NExpTwo j v ∧ NMul a m x ∧ NMul v k y ∧ NMul B y t ∧ Sub x t

theorem FO.growth (w B k : M) : Internal₂ (Growth w B k) := by
  intro α j m hj hm
  unfold Growth Sub
  repeat' first | apply FO.add | apply FO.mul | apply FO.expTwo | in_step

theorem growth_iff : Growth A.w h.val k.val j.val m.val ↔
    (h+j)*m ≤ h*(pow2 j*k) := by
  constructor
  · rintro ⟨a,v,x,y,t,aw,vw,xw,yw,tw,aj,pv,ax,vy,bt,le⟩
    rw [Num.add_eq h j ⟨a,aw⟩ aj,Num.pow_eq j ⟨v,vw⟩ pv,
      Num.mul_eq ⟨a,aw⟩ m ⟨x,xw⟩ ax,Num.mul_eq ⟨v,vw⟩ k ⟨y,yw⟩ vy,
      Num.mul_eq h ⟨y,yw⟩ ⟨t,tw⟩ bt]
    exact le
  · exact fun le => ⟨_,_,_,_,_,(h+j).mem,(pow2 j).mem,((h+j)*m).mem,(pow2 j*k).mem,
      (h*(pow2 j*k)).mem,Num.add _ _,pow2_exp _,Num.mul _ _,Num.mul _ _,Num.mul _ _,le⟩

theorem Plan.block (pl : Plan Y R i.val k.val) (tb : Two b)
    (ne : InhabitedSet R) (no : ¬ MatrixOffer A.w b n.val Y R) :
    ∃ m : Num A, Plan Y R (i+spanCount n).val m.val ∧ m+m ≤ pow2 (spanCount n)*k := by
  let h := spanCount n
  let P := fun j : Num A => ∃ m : Num A, Plan Y R (i+j).val m.val ∧ (h+j)*m ≤ h*(pow2 j*k)
  let Q := fun j => ∃ d m, d ∈ᵐ A.w ∧ m ∈ᵐ A.w ∧ NAdd i.val j d ∧
    Plan Y R d m ∧ Growth A.w h.val k.val j m
  have dq : PredD (fun v : Fin 1 → M => Q (v 0)) := by
    unfold Q
    repeat' first | apply FO.growth | apply FO.plan | apply FO.add | in_step
  have iff : ∀ j : Num A, P j ↔ Q j.val := by
    intro j
    constructor
    · rintro ⟨m,plan,le⟩
      exact ⟨_,_,(i+j).mem,m.mem,Num.add i j,plan,growth_iff.mpr le⟩
    · rintro ⟨d,m,dw,mw,add,plan,le⟩
      refine ⟨⟨m,mw⟩,?_,growth_iff.mp le⟩
      rw [Num.add_eq i j ⟨d,dw⟩ add]
      exact plan
  have base : P 0 := by
    refine ⟨k,?_,?_⟩
    · rw [add_zero]
      exact pl
    · rw [add_zero,pow2_zero,one_mul]
  have step : ∀ j, P j → P (j+1) := by
    rintro j ⟨m,plan,le⟩
    obtain ⟨x,px,lx⟩ := Plan.step (n := n) (k := m) (i := i+j) plan tb ne no j
    refine ⟨x,?_,?_⟩
    · rw [← add_assoc]
      exact px
    · rw [← add_assoc,pow2_next,add_mul (pow2 j) (pow2 j),mul_add]
      refine lx.trans ?_
      rw [mul_add]
      exact add_le_add le le
  obtain ⟨m,plan,le⟩ := Num.induction P Q dq iff base step h
  rw [add_mul,← mul_add] at le
  exact ⟨m,plan,le_of_mul_le_mul_left le (spanPos n)⟩

end IU844
