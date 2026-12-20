module
public import SKColdPhysicalPeriodizedAction
public import SKColdWindingResidueEquiv
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open Winding

def actualFreeCyclicRow {r : ℕ} (Γ h : ℝ) (a b : ZMod r) : ℝ :=
  (if b=a+1 then meshFreeBond (Marked.rho Γ h) else 0)+
  (if b=a-1 then meshFreeBond (Marked.rho Γ h) else 0)

private theorem half_retarded_row {r : ℕ} [NeZero r] (Γ h : ℝ) {K : ℝ→ℝ}
    (he : Function.Even K) (a b : ZMod r) (n : ℕ) :
    ((if b=a+(physicalDisp (n+1):ZMod r) then physicalDispJ Γ h K (n+1) else 0)+
     (if b=a-(physicalDisp (n+1):ZMod r) then physicalDispJ Γ h K (n+1) else 0)) =
      h^2*((if project r (n+1)=b-a then K (h*((n:ℝ)+1)) else 0)+
           (if project r (-(n+1))=b-a then K (h*((-(n+1:ℤ)):ℝ)) else 0)) := by
  have ep : b=a+(physicalDisp (n+1):ZMod r) ↔ project r (n+1)=b-a := by
    simp only [physicalDisp,project,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one]
    constructor <;> intro hx <;> rw [hx] <;> abel
  have em : b=a-(physicalDisp (n+1):ZMod r) ↔ project r (-(n+1))=b-a := by
    simp only [physicalDisp,project,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Nat.cast_add,Nat.cast_one]
    constructor
    · intro hx
      rw [hx]
      abel
    · intro hx
      calc
        b = a + (b-a) := by abel
        _ = _ := by rw [← hx]; abel
  have hK : K (h*((-(n+1:ℤ)):ℝ))=K (h*((n:ℝ)+1)) := by
    push_cast
    rw [mul_neg,he _]
  simp only [ep,em,hK,physicalDispJ]
  split_ifs <;> ring

/-- The original uncut cyclic current row is the exact nearest free
    cyclic row plus h² times the full ordinary-time periodized bath.
    The removed z=0 self-interaction is explicit on the diagonal. -/
theorem literal_cyclic_period_row {r : ℕ} [NeZero r] (hr : 0<r)
    {Γ h β : ℝ} (hh : 0<h) (hb : β=h*r)
    {K : ℝ→ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ)))
    (a b : ZMod r) (c : ℤ) (hc : project r c=b-a) :
    summablePeriodRow physicalDisp (physicalDispJ Γ h K) a b =
      actualFreeCyclicRow Γ h a b+
        h^2*(periodizedBath β K (h*(c:ℝ))-(if b=a then K 0 else 0)) := by
  let J := physicalDispJ Γ h K
  let rp (n : ℕ) := (if b=a+(physicalDisp n:ZMod r) then J n else 0)+
    (if b=a-(physicalDisp n:ZMod r) then J n else 0)
  have hrp : Summable rp :=
    ((physicalDispJ_abs_summable (Γ:=Γ) hh hI he hn hm).mul_left 2).of_norm_bounded (fun n=>by
      rw [Real.norm_eq_abs]
      dsimp [rp,J]
      split <;> split <;> simp only [zero_add,add_zero,abs_zero,←two_mul,abs_mul,
        abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] <;> linarith [abs_nonneg (physicalDispJ Γ h K n)])
  let B (z : ℤ) := if project r z=b-a then K (h*(z:ℝ)) else 0
  have hbAbs (x : ℝ) : K |x|=K x := by
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx),he x]
  have hAbs : Summable (fun z : ℤ=>K (h*(z:ℝ))) := by
    simpa only [hbAbs] using sampled_bath_real_summable hh hI he hn hm
  have hBs : Summable B := hAbs.of_norm_bounded (fun z=>by
    by_cases hh' : project r z=b-a
    · simp [B,hh',Real.norm_eq_abs,abs_of_nonneg (hn _)]
    · simp [B,hh',hn])
  have hB0 : B 0=(if b=a then K 0 else 0) := by
    unfold B
    simp only [project,Int.cast_zero,mul_zero]
    congr 1
    exact propext ⟨fun h' => sub_eq_zero.mp h'.symm, fun h' => by rw [h',sub_self]⟩
  have hSumB : (∑' z : ℤ,B z)=periodizedBath β K (h*(c:ℝ)) := by
    rw [periodizedBath_on_actual_winding r hr hb K c]
    change _ = ∑' z : {z : ℤ // project r z=project r c},K (h*(z.val:ℝ))
    rw [hc]
    refine Eq.trans ?_ (_root_.tsum_subtype {z : ℤ | project r z=b-a} (fun z=>K (h*(z:ℝ)))).symm
    apply tsum_congr
    intro z
    by_cases h' : project r z=b-a <;> simp [B,h',Set.indicator]
  have pp : Summable (fun n : ℕ=>B ((n:ℤ)+1)) :=
    hBs.comp_injective (fun n m h=>by exact_mod_cast (add_right_cancel h))
  have pm : Summable (fun n : ℕ=>B (-((n:ℤ)+1))) :=
    hBs.comp_injective (fun n m h=>by
      have q := neg_injective h
      exact_mod_cast (add_right_cancel q))
  have hTail : (∑' n : ℕ,rp (n+1)) = h^2*((∑' n : ℕ,B ((n:ℤ)+1)) + ∑' n : ℕ,B (-((n:ℤ)+1))) := by
    have e (n : ℕ) : rp (n+1)=h^2*(B ((n:ℤ)+1)+B (-((n:ℤ)+1))) := by
      simpa only [rp,B,J,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one] using half_retarded_row Γ h he a b n
    simp_rw [e]
    rw [tsum_mul_left,pp.tsum_add pm]
  change (∑' n : ℕ,rp n)=_
  rw [hrp.tsum_eq_zero_add,hTail]
  have hBsum := tsum_of_add_one_of_neg_add_one pp pm
  have hF : rp 0=actualFreeCyclicRow Γ h a b := by simp [rp,J,physicalDisp,physicalDispJ,actualFreeCyclicRow]
  rw [hF,←hSumB,hBsum,hB0]
  ring

end SKCold.Current
end

#print axioms SKCold.Current.literal_cyclic_period_row
