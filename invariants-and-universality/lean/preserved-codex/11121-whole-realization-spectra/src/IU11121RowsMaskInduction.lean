import IU11121RowsOneLess
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N

def LossCode (V : ZFCModel.{0}) (m X s j k l e c a : V.obj) :=
  V.sub a c → ∀ h n w, Mask V.toSets m h → V.sub s h → WeightGraph V X h n w →
    NatAdd V.toSets j a n → ∃ p q r t, powerNat V.toSets V.two a p ∧
      NatMul V.toSets k w q ∧ NatMul V.toSets p e r ∧ NatAdd V.toSets q r t ∧ V.sub l t

def LossAt (V : ZFCModel.{0}) (m X s : V.obj) (k l e c a : Iℕ V) :=
  a ≤ c → ∀ h, Mask V.toSets m h → V.sub s h → number V h = number V s + a →
    l ≤ k * weightBelow V X h + internalExp 2 a * e

theorem loss_read (mf : FiniteSet V m) (fx : FiniteSet V X) {κ τ ε χ : Iℕ V} :
    LossCode V m X s (number V s).val κ.val τ.val ε.val χ.val α.val ↔
      LossAt V m X s κ τ ε χ α := by
  constructor
  · intro h ac t ms su eq
    obtain ⟨p,q,r,u,ep,mq,mr,ad,lt⟩ := h ac t _ _ ms su
      ((weight_graph fx (mask_fin mf ms)).mpr ⟨rfl,rfl⟩) (add_iff.mpr (congrArg Subtype.val eq))
    rw [binary_power] at ep
    subst p
    rw [mul_iff] at mq mr
    subst q r
    rw [add_iff] at ad
    subst u
    exact lt
  intro h ac t n w mt su wt add
  obtain ⟨rfl,rfl⟩ := (weight_graph fx (mask_fin mf mt)).mp wt
  exact ⟨_,_,_,_,binary_power.mpr rfl,mul_iff.mpr rfl,mul_iff.mpr rfl,add_iff.mpr rfl,
    h ac _ mt su (ProductSpace.N.ext (add_iff.mp add))⟩

theorem loss_induct (mf : FiniteSet V m) (fx : FiniteSet V X) {κ τ ε χ : Iℕ V}
    (zero : LossAt V m X s κ τ ε χ 0)
    (step : ∀ a : Iℕ V, LossAt V m X s κ τ ε χ a → LossAt V m X s κ τ ε χ (a+1))
    (n : Iℕ V) : LossAt V m X s κ τ ε χ n := by
  have ind := V.induct
    (push m (push X (push s (push (number V s).val (push κ.val (push τ.val (push ε.val (V.env χ.val))))))))
    (fun z => LossCode V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 0)) (by
      unfold LossCode
      repeat' first | apply liftpowerNat | apply codeMask | apply D.sub | apply dWeightGraph | apply codeNatMul | apply codeNatAdd | apply D.some | apply D.both | apply D.every | apply D.imp | apply tTwo | apply tIndex)
  apply (loss_read mf fx).mp
  refine ind ((loss_read mf fx).mpr zero) ?_ _ n.num
  intro a ma ih
  let r : Iℕ V := ⟨a,ma⟩
  change LossCode V m X s (number V s).val κ.val τ.val ε.val χ.val (V.succ r.val)
  rw [← next_val]
  exact (loss_read mf fx).mpr (step r ((loss_read mf fx).mp ih))

theorem loss_bound (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ms : Mask V.toSets m s)
    {κ ε χ : Iℕ V} (upper : ∀ h, Mask V.toSets m h → V.sub s h →
      number V h ≤ number V s + χ → κ * weightBelow V X h ≤ κ * weightBelow V X s + ε)
    (n : Iℕ V) :
    LossAt V m X s κ (κ * weightBelow V X s + ε) ε χ n := by
  refine loss_induct mf (ticket_fin (finite_space mf sp) bf ts) ?_ ?_ n
  · intro _ h mh sh eq
    by_cases e : s = h
    · rw [← e,exp_zero,one_mul]
    obtain ⟨g,r,mg,_,sg,_,cg,_⟩ := one_less mf sp bf ts ms mh sh e
    rw [add_zero] at eq
    have le := number_mono (mask_fin mf mg) sg
    exact ((lt_of_le_of_lt le (plus_incr _ ProductSpace.N.one_pos)).ne (eq.symm.trans cg)).elim
  intro a ih ac h mh sh eq
  have le := step_le.mp ac
  rw [← add_assoc] at eq
  have ne : s ≠ h := by
    rintro rfl
    exact (plus_incr (number V s) (next_pos a)).ne (eq.trans (add_assoc _ _ _))
  obtain ⟨g,r,mg,mr,sg,sr,cg,cr,sum⟩ := one_less mf sp bf ts ms mh sh ne
  have size : number V g = number V s + a := add_right_cancel (cg.symm.trans eq)
  have bound : number V r ≤ number V s + χ := by
    rw [cr,eq,add_assoc]
    exact add_le_add_right ac _
  rw [exp_next]
  apply loss_step (ih le.le _ mg sg size) _ (upper _ mr sr bound)
  rw [mul_left_comm, sum, mul_add]

end
end IU11121.Spectra.FreshRows
