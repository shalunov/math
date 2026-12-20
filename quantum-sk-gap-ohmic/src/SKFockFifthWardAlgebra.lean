module

public import SKFockThirdWardAlgebra

@[expose] public section

namespace SKFock

open scoped BigOperators InnerProductSpace

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def rawWardD (Ω g : L → ℝ) : RawOp L :=
  ∑ j, (g j*Ω j) • rawDifference j

noncomputable def rawWardP (g : L → ℝ) : RawOp L := rawX*rawWardB g

private noncomputable def rightFiveBracket (A : RawOp L) : RawOp L →ₗ[ℝ] RawOp L where
  toFun B := bracket A B
  map_add' B C := bracket_add_right A B C
  map_smul' s B := bracket_smul_right A B s

omit [Fintype L] [DecidableEq L] in
private theorem five_bracket_mul_right (A B C : RawOp L) :
    bracket A (B*C) = bracket A B*C+B*bracket A C := by
  simp only [bracket,mul_sub,sub_mul,mul_assoc]
  abel

omit [Fintype L] [DecidableEq L] in
private theorem rawFiveX_sq : (rawX : RawOp L)*rawX=1 := by
  ext u q
  change u (flipEquiv (flipEquiv q)) = u q
  rw [flip_flip]

omit [Fintype L] [DecidableEq L] in
private theorem rawFiveZ_bracket_X :
    bracket (rawZ : RawOp L) rawX=(-2:ℝ) • rawWardR := by
  ext u q
  change spinSign q*u (flipEquiv q)-spinSign (flipEquiv q)*u (flipEquiv q)=
    (-2:ℝ)*(spinSign (flipEquiv q)*u (flipEquiv q))
  rw [spinSign_flip]
  ring

theorem rawH_bracket_wardB (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    bracket (rawHamiltonian Ω Γ g) (rawWardB g) = rawWardD Ω g := by
  change rightFiveBracket (rawHamiltonian Ω Γ g) (rawWardB g) = _
  rw [rawWardB,map_sum,rawWardD]
  apply Finset.sum_congr rfl
  intro j _
  change bracket (rawHamiltonian Ω Γ g) (g j • rawSum j)=_
  rw [bracket_smul_right,rawH_bracket_sum,smul_smul]

theorem rawWardB_bracket_wardD (Ω g : L → ℝ) :
    bracket (rawWardB g) (rawWardD Ω g) =
      (2 * ∑ j, Ω j*(g j)^2) • (1 : RawOp L) := by
  change rightFiveBracket (rawWardB g) (rawWardD Ω g)=_
  rw [rawWardD,map_sum,Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  change bracket (rawWardB g) ((g j*Ω j) • rawDifference j)=_
  rw [bracket_smul_right]
  have h : bracket (rawWardB g) (rawDifference j)=(2*g j) • (1 : RawOp L) := by
    change bracketLeft (rawDifference j) (rawWardB g) = _
    rw [rawWardB,map_sum,Finset.sum_eq_single j]
    · change bracket (g j • rawSum j) (rawDifference j)=_
      rw [bracket_smul_left,bracket_sum_difference_same,smul_smul,mul_comm (g j)]
    · intro k _ hkj
      change bracket (g k • rawSum k) (rawDifference j)=0
      rw [bracket_smul_left,(bracket_sum_other k j hkj).2,smul_zero]
    · simp
  rw [h,smul_smul]
  congr 1
  ring

theorem rawX_bracket_wardB (g : L → ℝ) :
    bracket (rawX : RawOp L) (rawWardB g)=0 := by
  change rightFiveBracket rawX (rawWardB g)=0
  rw [rawWardB,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  change bracket (rawX : RawOp L) (g j • rawSum j)=0
  rw [bracket_smul_right,(x_bracket j).1,smul_zero]

private theorem rawX_bracket_wardD (Ω g : L → ℝ) :
    bracket (rawX : RawOp L) (rawWardD Ω g)=0 := by
  change rightFiveBracket rawX (rawWardD Ω g)=0
  rw [rawWardD,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  change bracket (rawX : RawOp L) ((g j*Ω j) • rawDifference j)=0
  rw [bracket_smul_right,(x_bracket j).2,smul_zero]

private theorem rawWardB_bracket_wardR (g : L → ℝ) :
    bracket (rawWardB g) rawWardR=0 := by
  change bracketLeft rawWardR (rawWardB g)=0
  rw [rawWardB,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  change bracket (g j • rawSum j) rawWardR=0
  rw [bracket_smul_left,rawSum_bracket_rawWardR,smul_zero]

theorem rawH_bracket_wardX (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    bracket (rawHamiltonian Ω Γ g) rawX=(-2:ℝ) • (rawWardR*rawWardB g) := by
  have hdiag : bracket (rawDiag (energy Ω)) rawX=0 := by
    ext u q
    change energy Ω q*u (flipEquiv q)-energy Ω (flipEquiv q)*u (flipEquiv q)=0
    rw [show energy Ω (flipEquiv q)=energy Ω q by rfl,sub_self]
  have hXX : bracket (rawX : RawOp L) rawX=0 := sub_self _
  rw [rawHamiltonian,bracket_add_left,bracket_add_left,hdiag,bracket_smul_left,hXX,
    smul_zero,add_zero,zero_add]
  change bracketLeft rawX _ = _
  rw [map_sum,rawWardB,Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change bracket (g j • (rawZ*rawSum j)) rawX=(-2:ℝ) • (rawWardR*(g j • rawSum j))
  have h : bracket (rawSum j) rawX=0 :=
    sub_eq_zero.mpr (sub_eq_zero.mp (x_bracket j).1).symm
  rw [bracket_smul_left,bracket_mul_left,h,rawFiveZ_bracket_X,
    mul_zero,zero_add,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_comm (g j)]

theorem rawH_bracket_wardP (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    bracket (rawHamiltonian Ω Γ g) (rawWardP g) =
      rawX*rawWardD Ω g+(-2:ℝ) • (rawWardR*(rawWardB g)^2) := by
  rw [rawWardP,five_bracket_mul_right,rawH_bracket_wardX,rawH_bracket_wardB,
    smul_mul_assoc,pow_two,mul_assoc,add_comm]

/-- The actual microscopic bath field cubic appears, with the exact R102
coefficient, in the double commutator of the physical spin-flip bath force. -/
theorem rawWardP_double_bracket (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    bracket (rawWardP g) (bracket (rawHamiltonian Ω Γ g) (rawWardP g)) =
      (2 * ∑ j, Ω j*(g j)^2) • (1 : RawOp L) -
        (4:ℝ) • (rawZ*(rawWardB g)^3) := by
  let B := rawWardB g
  let D := rawWardD Ω g
  let X : RawOp L := rawX
  let R : RawOp L := rawWardR
  have hBX : B*X=X*B := (sub_eq_zero.mp (rawX_bracket_wardB g)).symm
  have hDX : D*X=X*D := (sub_eq_zero.mp (rawX_bracket_wardD Ω g)).symm
  have hBR : B*R=R*B := sub_eq_zero.mp (rawWardB_bracket_wardR g)
  have hBX2 : B^2*X=X*B^2 := by
    calc
      _ = B*(B*X) := by noncomm_ring
      _ = _ := by rw [hBX,←mul_assoc,hBX]; noncomm_ring
  have hXD : bracket (X*B) (X*D)=bracket B D := by
    have hA : (X*B)*(X*D)=(X*X)*(B*D) := by
      calc
        _ = X*(B*X)*D := by noncomm_ring
        _ = _ := by rw [hBX]; noncomm_ring
    have hC : (X*D)*(X*B)=(X*X)*(D*B) := by
      calc
        _ = X*(D*X)*B := by noncomm_ring
        _ = _ := by rw [hDX]; noncomm_ring
    have hsq : X*X=1 := rawFiveX_sq
    simp only [bracket,hA,hC,hsq,one_mul]
  have hRB : bracket (X*B) (R*B^2)=(2:ℝ) • (rawZ*B^3) := by
    have hA : (X*B)*(R*B^2)=(X*R)*B^3 := by
      calc
        _ = X*(B*R)*B^2 := by noncomm_ring
        _ = _ := by rw [hBR]; noncomm_ring
    have hC : (R*B^2)*(X*B)=(R*X)*B^3 := by
      calc
        _ = R*(B^2*X)*B := by noncomm_ring
        _ = _ := by rw [hBX2]; noncomm_ring
    unfold bracket
    rw [hA,hC,←sub_mul]
    change bracket rawX rawWardR*B^3=_
    rw [rawX_bracket_rawWardR,smul_mul_assoc]
  rw [rawH_bracket_wardP]
  change bracket (X*B) (X*D+(-2:ℝ) • (R*B^2))=_
  rw [bracket_add_right,bracket_smul_right,hXD,hRB,smul_smul]
  change bracket (rawWardB g) (rawWardD Ω g)+((-2:ℝ)*2) • _=_
  rw [rawWardB_bracket_wardD,sub_eq_add_neg]
  have hscale (A : RawOp L) : ((-2:ℝ)*2) • A= -((4:ℝ) • A) := by
    calc
      _ = (-(4:ℝ)) • A := congrArg (fun c : ℝ=>c • A) (by norm_num)
      _ = _ := neg_smul (4:ℝ) A
  exact congrArg (fun v : RawOp L => (2*∑ j,Ω j*(g j)^2) • (1:RawOp L)+v) (hscale _)

theorem rawWardP_power (g : L → ℝ) {f : Raw L} {k : ℕ} (hf : PowerDomain (k+1) f) :
    PowerDomain k (rawWardP g f) := by
  change PowerDomain k (fun q => rawWardB g f (flipEquiv q))
  exact powerDomain_flip (rawWardB_power g hf)

end SKFock

#print axioms SKFock.rawH_bracket_wardP
#print axioms SKFock.rawWardP_double_bracket
#print axioms SKFock.rawWardP_power
