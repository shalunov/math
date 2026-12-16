module

public import SeedState
public import BellFourier
public import BellTail

@[expose] public section

/-! Bilateral Pauli twirling, written as a correlated phase flip
(dephasing unequal parity) followed by a correlated bit flip. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Hash
open Marginal.Seed

def bit (t : Bool) : B := if t then 1 else 0
def parity (z : Two) := bit z.1 + bit z.2
def flip (z : Two) : Two := (!z.1,!z.2)
def vec (l : Label) (z : Two) :=
  if parity z = l.1 then sign (bit z.1 * l.2) else 0
def phi (l : Label) : Op Two := (1/2:ℂ) • Seed.pure (vec l)
def law (ρ : Op Two) (l : Label) := prob ρ (phi l)

lemma phi_apply (l : Label) (x y : Two) : phi l x y = vec l x * vec l y /2 := by
  have h : star (vec l y) = vec l y := by unfold vec;split <;> simp
  simp only [phi,Matrix.smul_apply,Seed.pure,of_apply,h,smul_eq_mul];ring

lemma target_phi : phi 0 = Bell := by
  have h : vec 0 = pair 1 := by
    funext z; obtain ⟨a,b⟩ := z
    cases a <;> cases b <;> simp [vec,parity,bit,pair,bit_double]
  rw [phi,h];rfl

lemma phi_psd (l : Label) : 0 ≤ phi l := by
  let K : Matrix Two Unit ℂ := Matrix.of fun x _ => vec l x
  have eq : K*Kᴴ = Seed.pure (vec l) := by ext;simp [K,Seed.pure,Matrix.mul_apply]
  have h := posSemidef_self_mul_conjTranspose K
  rw [eq] at h
  exact (h.smul (by rw [Complex.nonneg_iff];norm_num : (0:ℂ) ≤ 1/2)).nonneg

lemma complete_phi : ∑ l, phi l = 1 := by
  ext a b;obtain ⟨x,y⟩ := a;obtain ⟨z,w⟩ := b
  cases x <;> cases y <;> cases z <;> cases w <;>
      simp [Label,Fintype.sum_prod_type,two_values,phi_apply,vec,parity,bit,bit_double,
        Matrix.one_apply,sign] <;> ring

lemma law_mass {ρ : Op Two} (hs : State ρ) : ∑ l, law ρ l = 1 := by
  simp only [law,prob,← Complex.re_sum,← Matrix.trace_sum,← Finset.mul_sum,complete_phi]
  exact hs.2

lemma law_prob {ρ : Op Two} (hs : State ρ) (l : Label) :
    (law ρ l:ℂ) = Matrix.trace (ρ * phi l) := by
  have h : star (Matrix.trace (ρ * phi l)) = Matrix.trace (ρ * phi l) := by
    rw [← trace_conjTranspose,conjTranspose_mul,(phi_psd l).posSemidef.isHermitian.eq,
      hs.1.posSemidef.isHermitian.eq,trace_mul_comm]
  have hi := congrArg Complex.im h
  simp only [Complex.star_def,Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im];linarith

def twirl (ρ : Op Two) : Op Two := Matrix.of fun z w =>
    if parity z = parity w then (ρ z w + ρ (flip z) (flip w)) / 2 else 0

lemma phase_flip (ρ : Op Two) (z w : Two) :
    (if parity z = parity w then ρ z w else 0) =
    (ρ z w + (sign (bit z.1)*sign (bit z.2))*ρ z w*(sign (bit w.1)*sign (bit w.2))) / 2 := by
  obtain ⟨a,b⟩ := z;obtain ⟨c,d⟩ := w
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [parity,bit,sign,bit_double] <;> ring

set_option maxHeartbeats 1000000 in
lemma twirl_decomposition {ρ : Op Two} (hs : State ρ) (a b : Two) :
    twirl ρ a b = ∑ l, (law ρ l:ℂ) * phi l a b := by
  simp_rw [law_prob hs]
  obtain ⟨x,y⟩ := a;obtain ⟨z,w⟩ := b
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [Label,Fintype.sum_prod_type,two_values,phi_apply,vec,parity,bit,bit_double,
      sign,twirl,flip,Matrix.trace,Matrix.mul_apply] <;> ring

#print axioms twirl_decomposition
end Marginal.Hash
end
