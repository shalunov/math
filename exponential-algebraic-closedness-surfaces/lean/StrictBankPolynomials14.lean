module
public import StrictUniversalChowBank14
public import StrictChowDegree14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {σ : Type} [Fintype σ] {D : ℕ}
abbrev BoxSlot (σ : Type) [Fintype σ] (D : ℕ) := ↥(expBox σ D)
def pack (c : BoxSlot σ D→ℂ) : MvPolynomial σ ℂ := ∑s,monomial s.val (c s)
def rowOf (P : MvPolynomial σ ℂ) (D : ℕ) (s : BoxSlot σ D):ℂ:=P.coeff s.val
def weight (s : σ→₀ℕ):ℕ:=s.sum fun _ e=>e
def allowed (k : ℕ) (c : BoxSlot σ D→ℂ) := ∀s,k<weight s.val → c s=0

theorem coeff_pack (c : BoxSlot σ D→ℂ) (s : σ→₀ℕ) :
    (pack c).coeff s=if h:s∈expBox σ D then c ⟨s,h⟩ else 0 := by
  rw [pack,coeff_sum]
  simp only [coeff_monomial]
  by_cases h:s∈expBox σ D
  · rw [dif_pos h,Finset.sum_eq_single (⟨s,h⟩ : BoxSlot σ D)]
    · simp
    · intro b hb neq
      simp [show b.val≠s from fun e=>neq (Subtype.ext e)]
    · simp
  · simp [h,show ∀b:BoxSlot σ D,b.val≠s from fun b eq=>h (eq ▸ b.property)]

theorem pack_at (c : BoxSlot σ D→ℂ) (s : BoxSlot σ D) : (pack c).coeff s.val=c s := by
  simp [coeff_pack,s.property]

theorem pack_row (P : MvPolynomial σ ℂ) (bd:P.totalDegree≤D) : pack (rowOf P D)=P := by
  ext s
  rw [coeff_pack]
  by_cases h:s∈expBox σ D
  · simp [h,rowOf]
  · simp only [dif_neg h]
    exact (notMem_support_iff.mp (fun mem=>h (support_box P D bd mem))).symm

theorem allowed_iff (k:ℕ) (c : BoxSlot σ D→ℂ) : allowed k c ↔ (pack c).totalDegree≤k := by
  constructor
  · intro hc
    apply Finset.sup_le
    intro s mem
    by_contra! high
    have nz:=mem_support_iff.mp mem
    rw [coeff_pack] at nz
    split at nz
    · next hs => exact nz (hc ⟨s,hs⟩ high)
    · exact nz rfl
  · intro bound s high
    by_contra nz
    have mem : s.val∈(pack c).support:=mem_support_iff.mpr (pack_at c s ▸ nz)
    exact (not_lt_of_ge ((le_totalDegree mem).trans bound)) high

theorem normalized_unique {F : MvPolynomial σ ℂ} (nf:F≠0) (bd:F.totalDegree≤D)
    (i:BoxSlot σ D) (ni:F.coeff i.val≠0) :
    ∃!c : BoxSlot σ D→ℂ, F∣pack c ∧ c i=1 ∧ allowed F.totalDegree c := by
  let a:ℂ:=(F.coeff i.val)⁻¹
  let G:=C a * F
  have gdeg:G.totalDegree≤F.totalDegree := by simpa only [G,totalDegree_C,zero_add] using totalDegree_mul (C a) F
  let v:=rowOf G D
  have gv:pack v=G:=pack_row G (gdeg.trans bd)
  refine ⟨v,⟨gv ▸ dvd_mul_left F _,?_,(allowed_iff _ _).mpr (gv ▸ gdeg)⟩,?_⟩
  · change G.coeff i.val=1
    change (C a * F).coeff i.val=1
    rw [coeff_C_mul]; exact inv_mul_cancel₀ ni
  · rintro c ⟨⟨P,eq⟩,pivot,ac⟩
    have ne : P≠0 := by
      intro no
      have e : c i=0 := (pack_at c i).symm.trans (by rw [eq,no,mul_zero]; rfl)
      exact one_ne_zero (pivot ▸ e)
    have pp:= (allowed_iff _ _).mp ac
    rw [eq,totalDegree_mul_of_isDomain nf ne] at pp
    have deg:P.totalDegree=0:=by omega
    have pc:=totalDegree_eq_zero_iff_eq_C.mp deg
    have pi (s : BoxSlot σ D) : c s=P.coeff 0*F.coeff s.val := by
      calc
        c s = (F * P).coeff s.val := (pack_at c s).symm.trans (congrArg (fun p : MvPolynomial σ ℂ=>p.coeff s.val) eq)
        _ = (C (P.coeff 0)*F).coeff s.val := congrArg (fun p : MvPolynomial σ ℂ=>p.coeff s.val) ((mul_comm F P).trans (congrArg (· *F) pc))
        _ = _ := coeff_C_mul _ _ _
    have aeq:P.coeff 0=a := by
      change P.coeff 0=(F.coeff i.val)⁻¹
      apply (mul_left_inj' ni).mp
      rw [inv_mul_cancel₀ ni]
      exact (pi i).symm.trans pivot
    funext s
    exact (pi s).trans (by rw [aeq]; exact (coeff_C_mul _ _ _).symm)
end EAC.ResultI.Return14
end
