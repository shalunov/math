import BallotQR

/-! Binary numerals of width k enumerate exactly the internal k-bit
words. The uniqueness argument runs in the model as well. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o x y : V}

def Digits (o x : V) (n j : BN M) :=
  ∀ i : BN M, i ≺ n → M.App x i.val (h.brDigit o (h.bp j i)).val

def DigitsRel (o x n j : V) :=
  ∀ i, M.E i n → ∃ k w, M.Enc h.pairTable j i k ∧ M.App (h.brDigit o).g k w ∧ M.App x i w

theorem digits_rel (o x : V) (n j : BN M) :
    h.DigitsRel o x n.val j.val ↔ h.Digits o x n j := by
  constructor
  · intro test i hi
    obtain ⟨_,_,e,q,r⟩ := test _ hi
    obtain rfl := h.enc_val e (h.benc j i)
    obtain rfl := h.app_unique (h.brDigit o).rt.1 q ((h.brDigit o).app _)
    exact r
  · intro test i hi
    let t : BN M := ⟨i,(h.nat_props n.property).1 _ hi⟩
    exact ⟨_,_,h.benc j t,(h.brDigit o).app _,test t hi⟩

def DigitBound (o : V) (n : BN M) :=
  ∀ x, M.IsFun x n.val M.two →
    ∃ j : BN M, j ≺ h.brPow o n ∧ h.Digits o x n j ∧
      ∀ t, t ≺ h.brPow o n → h.Digits o x n t → t = j

theorem digit_step_bound (go : h.DigitBound o a) : h.DigitBound o (S a) := by
  intro x fx
  obtain ⟨v,hv,xv,_⟩ := fx.2 _ (h.ord_zero a.property)
  let b : BN M := ⟨v,(h.nat_props (h.ind.2 _ (h.ind.2 _ h.ind.1))).1 _ hv⟩
  obtain ⟨y,fy,ey⟩ := h.function a.val M.two (fun i t => M.App x (M.succ i) t)
    (by zf_form) (fun i hi => by
      obtain ⟨t,ht,xt,u⟩ := fx.2 _ (h.succ_below a.property hi)
      exact ⟨_,ht,xt,fun _ _ => u _⟩)
  obtain ⟨j,hj,valid,un⟩ := go _ fy
  rw [h.br_pow_s]
  refine ⟨D₂ j ⊞ b,(h.qr_lt j b _ hv).mpr hj,?_,?_⟩
  · intro i hi
    rcases h.bcases i with rfl|⟨i,rfl⟩
    · rw [h.digit_zero o j b hv]
      exact xv
    · rw [h.digit_step o j b i hv]
      exact ((ey _ _).mp (valid i (h.ord_prev a.property hi))).2.2
  · intro t ht dig
    obtain ⟨i,w,hw,rfl⟩ := h.qr_decomp t
    have z := dig Z (h.ord_zero a.property)
    rw [h.digit_zero o i w hw] at z
    obtain rfl : w = b := Subtype.ext (h.app_unique fx z xv)
    have eq : i = j := by
      apply un _ ((h.qr_lt i b _ hv).mp ht)
      intro l hl
      have u := dig (S l) (h.succ_below a.property hl)
      rw [h.digit_step o i b l hv] at u
      exact (ey _ _).mpr ⟨hl,h.digit_bit o i l,u⟩
    rw [eq]

theorem digit_bound (o : V) (n : BN M) : h.DigitBound o n := by
  let P := fun i => ∀ u, M.App (h.brPow o).g i u → ∀ x, M.IsFun x i M.two →
    ∃ j, M.E j u ∧ h.DigitsRel o x i j ∧ ∀ t, M.E t u → h.DigitsRel o x i t → t = j
  refine h.st_ind (h.DigitBound o) P (by unfold P DigitsRel Enc IsFun; zf_form) ?_ ?_
    (fun _ go => h.digit_step_bound go) n
  · intro m
    constructor
    · intro p x fx
      obtain ⟨j,hj,d,det⟩ := p _ ((h.brPow o).app m) _ fx
      let t : BN M := ⟨j,(h.nat_props (h.brPow o m).property).1 _ hj⟩
      exact ⟨t,hj,(h.digits_rel _ _ _ _).mp d,
        fun _ e s => Subtype.ext (det _ e ((h.digits_rel _ _ _ _).mpr s))⟩
    · intro p _ e x fx
      obtain rfl := h.app_unique (h.brPow o).rt.1 e ((h.brPow o).app m)
      obtain ⟨j,hj,d,det⟩ := p x fx
      refine ⟨_,hj,(h.digits_rel _ _ _ _).mpr d,?_⟩
      intro t ht st
      let i : BN M := ⟨t,(h.nat_props (h.brPow o m).property).1 _ ht⟩
      exact congrArg Subtype.val (det i ht ((h.digits_rel o x m i).mp st))
  · intro x _
    rw [h.br_pow_z]
    exact ⟨Z,h.ord_next,fun _ e => (h.empty e).elim,
      fun _ e _ => Subtype.ext ((h.succ.mp e).resolve_left h.empty)⟩

end
end IU872.ZF.Ops.Model

