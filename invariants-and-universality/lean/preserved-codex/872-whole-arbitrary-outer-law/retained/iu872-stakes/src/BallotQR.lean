import BallotArith

/-! Every internal ordinal below twice a bound decomposes uniquely
into a lower index and a bit. The recursive quotient and remainder use
the model's actual successor operation and pairing. -/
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

variable {o : V}

def brQR (o : V) : h.BR o :=
  let t := (BR.R h o).comp (BR.R h o)
  let q := (BR.L h o).comp t
  let b := (BR.R h o).comp t
  let z := BR.Z h o
  let s := BR.S h o
  ((z.pair z).prim (b.test (q.pair (s.comp z)) ((s.comp q).pair z))).comp
    (z.pair (BR.I h o))

def brHalf (o : V) : h.BR o := (BR.L h o).comp (h.brQR o)
def brParity (o : V) : h.BR o := (BR.R h o).comp (h.brQR o)
def brShift (o : V) : h.BR o :=
  (BR.I h o).prim ((h.brHalf o).comp ((BR.R h o).comp (BR.R h o)))
def brDigit (o : V) : h.BR o := (h.brParity o).comp (h.brShift o)

theorem qr_zero (a : BN M) (e : h.brQR o a = h.bp b Z) :
    h.brQR o (S a) = h.bp b (S Z) := by
  simp only [brQR,BR.comp_app,BR.pair_app,BR.z,BR.ii] at e ⊢
  rw [BR.prim_s,e]
  simp [BR.test]

theorem qr_one (a : BN M) (e : h.brQR o a = h.bp b (S Z)) :
    h.brQR o (S a) = h.bp (S b) Z := by
  simp only [brQR,BR.comp_app,BR.pair_app,BR.z,BR.ii] at e ⊢
  rw [BR.prim_s,e]
  simp [BR.test]

theorem qr_double (o : V) (a : BN M) : h.brQR o (D₂ a) = h.bp a Z := by
  let P := fun i => ∃ j t, M.AddTrace i i j ∧ M.Enc h.pairTable i M.zero t ∧ M.App (h.brQR o).g j t
  refine h.st_ind (fun i => h.brQR o (D₂ i) = h.bp i Z) P
    (by unfold P AddTrace Enc; zf_form) ?_ (by simp [brQR,stDouble]) ?_ a
  · intro i
    constructor
    · rintro ⟨_,_,e,u,t⟩
      obtain rfl := h.st_val i i e
      obtain rfl := h.enc_val u (h.benc i Z)
      exact (h.brQR o).eq _ _ t
    · intro e
      have t := (h.brQR o).app (D₂ i)
      rw [e] at t
      exact ⟨_,_,h.st_trace i i,h.benc i Z,t⟩
  · intro i ih
    have step := h.qr_one _ (h.qr_zero _ ih)
    simpa only [stDouble,h.st_sadd,h.st_succ] using step

theorem twice_double (a : BN M) : M.Twice a.val (D₂ a).val := by
  let P := fun i => ∃ j, M.AddTrace i i j ∧ M.Twice i j
  refine h.st_ind (fun i => M.Twice i.val (D₂ i).val) P ?_ ?_ ?_ ?_ a
  · unfold P
    apply FO.ex
    exact .and (by unfold AddTrace; zf_form) (FO.twice (.prev .root) .last)
  · intro i
    exact ⟨fun ⟨_,t,q⟩ => h.st_val i i t ▸ q,fun x => ⟨_,h.st_trace i i,x⟩⟩
  · unfold stDouble; rw [h.st_zero]; exact h.twice_zero
  · intro i e
    unfold stDouble; rw [h.st_sadd,h.st_succ]; exact h.twice_step e

theorem qr_code (o : V) (a b : BN M) (hb : M.E b.val M.two) :
    h.brQR o (D₂ a ⊞ b) = h.bp a b := by
  rcases h.coin_case hb with e|e
  · obtain rfl : b = Z := Subtype.ext e
    rw [h.st_zero,h.qr_double]
  · obtain rfl : b = S Z := Subtype.ext e
    rw [h.st_succ,h.st_zero]
    exact h.qr_zero _ (h.qr_double _ _)

theorem qr_decomp (a : BN M) : ∃ i j, M.E (Subtype.val (j : BN M)) M.two ∧ a = D₂ i ⊞ j := by
  rcases h.twice_cover a.property with ⟨i,t⟩|⟨i,k,t,e⟩
  · let b : BN M := ⟨i,t.1⟩
    have eq := h.twice_props (h.twice_double b)
    refine ⟨b,Z,h.zero_bit,?_⟩
    rw [h.st_zero]
    exact Subtype.ext (eq.1 _ t)
  · let b : BN M := ⟨i,t.1⟩
    have eq := h.twice_props (h.twice_double b)
    refine ⟨b,S Z,h.one_bit,?_⟩
    rw [h.st_succ,h.st_zero]
    exact Subtype.ext (e.trans (congrArg M.succ (eq.1 _ t)))

theorem qr_lt (a b n : BN M) (hb : M.E b.val M.two) : D₂ a ⊞ b ≺ D₂ n ↔ a ≺ n := by
  have small : D₂ a ⊞ b ≺ D₂ (S a) := by
    unfold stDouble
    rw [h.st_sadd,h.st_succ]
    have le : b ≼ S Z := h.st_lts.mp hb
    apply h.st_lts.mpr
    simpa only [h.st_succ,h.st_zero] using (h.st_left (a ⊞ a)).mpr le
  constructor
  · intro lt
    exact (h.st_lt_or _ _).resolve_right fun u => h.st_not lt
      (st_trans (h.st_add_le u u) (h.st_grow _ _))
  · intro lt
    exact h.st_add_le (h.st_sle.mpr lt) (h.st_sle.mpr lt) _ small

theorem digit_zero (o : V) (a b : BN M) (hb : M.E b.val M.two) :
    h.brDigit o (h.bp (D₂ a ⊞ b) Z) = b := by
  simp [brDigit,brParity,brShift,h.qr_code o a b hb]

theorem digit_bit (o : V) (a b : BN M) :
    M.E (h.brDigit o (h.bp a b)).val M.two := by
  obtain ⟨i,j,hj,e⟩ := h.qr_decomp (h.brShift o (h.bp a b))
  simp only [brDigit,brParity,BR.comp_app,e,h.qr_code o i j hj,BR.r]
  exact hj

theorem digit_step (o : V) (a b j : BN M) (hb : M.E b.val M.two) :
    h.brDigit o (h.bp (D₂ a ⊞ b) (S j)) = h.brDigit o (h.bp a j) := by
  let f := h.brShift o
  let d := D₂ a ⊞ b
  let Q := fun i v => ∃ k, M.Enc h.pairTable d.val (M.succ i) k ∧ M.App f.g k v
  have same : f (h.bp a j) = f (h.bp d (S j)) := by
    refine h.br_loop f a (fun i t => t = f (h.bp d (S i))) Q
      (by unfold Q Enc; zf_form) ?_ ?_ ?_ j
    · intro i t
      constructor
      · rintro ⟨_,e,w⟩
        obtain rfl := h.enc_val e (h.benc d (S i))
        exact (f.eq _ _ w).symm
      · intro e
        rw [e]
        exact ⟨_,h.benc d (S i),f.app _⟩
    · simp [f,brShift,d,brHalf,h.qr_code o a b hb]
    · intro i ih
      have step (x y : BN M) : f (h.bp x (S y)) = h.brHalf o (f (h.bp x y)) := by
        simp only [f,brShift,BR.prim_s,BR.comp_app,BR.r]
      rw [step a i,step d (S i),ih]
  simp only [brDigit,BR.comp_app]
  exact congrArg (h.brParity o) same.symm

end
end IU872.ZF.Ops.Model

