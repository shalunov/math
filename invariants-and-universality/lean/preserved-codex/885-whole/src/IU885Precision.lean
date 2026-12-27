import IU885Imbalance
import IU885Conditional
/-! Choose the resolution for the band before its size is known, and
choose the integer grid afterwards. All parameters are model ordinals. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q)
variable {Q' p W ρ A J T S I R x m n : M}
variable {H K d s N E u : Amount M}

theorem at_least_one {x : Amount M} (h : 0 < x) : 1 ≤ x := by
  apply le_of_not_gt
  intro lt
  rcases ((0 : Amount M).is_next _).mp lt with v|v
  · exact not_lt_of_ge x.nonneg v
  · exact (ne_of_gt h) (Num.ext v)

def Fine (H K i E : Amount M) := 1 < E ∧
  ∀ N : Amount M, ∃ d s : Amount M, 0 < d ∧ 0 < s ∧ d = E*(N+1) ∧
    d = 2*H*K*s ∧ N ≤ s ∧ (i+1)*((N+1)*(d+N)) ≤ s*s

theorem fine (i : Amount M) (j : 0 < H) (k : 0 < K) : ∃ E, Fine H K i E := by
  let r := 2*H*K
  have hr : 0 < r := mul_pos (mul_pos zero_lt_two j) k
  let F := 2*(i+1)*r+2
  have hf : 1 < F := lt_of_lt_of_le one_lt_two (le_add_of_nonneg_left (2*(i+1)*r).nonneg)
  have v : 1 < r*F := lt_of_lt_of_le hf (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (at_least_one hr) F.nonneg)
  refine ⟨r*F,v,fun N => ?_⟩
  let u := N+1
  have un : N < u := lt_add_of_pos_right _ zero_lt_one
  have up : 0 < u := lt_of_le_of_lt N.nonneg un
  have nd : N ≤ r*F*u := un.le.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right v.le u.nonneg)
  have ns : N ≤ F*u := un.le.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf.le u.nonneg)
  refine ⟨r*F*u,F*u,mul_pos (lt_trans zero_lt_one v) up,mul_pos (lt_trans zero_lt_one hf) up,
    rfl,mul_assoc _ _ _,ns,?_⟩
  calc
    _ ≤ (i+1)*(u*(r*F*u+r*F*u)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl nd) u.nonneg) (i+1).nonneg
    _ = (2*(i+1)*r)*(F*u*u) := by ring
    _ ≤ F*(F*u*u) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (2 : Amount M).nonneg)
      (F*u*u).nonneg
    _ = _ := by ring

theorem light (h : RepresentativeLaw Q' p W ρ) (k : n ∈ₘ ωₘ) (a : Alphabet m n J)
    (e : 0 < E) (b : ∀ t, Tape t → ¬Heavy ρ (code (⟨1,E,e⟩ : Price M)) m n t)
    (pd : 0 < d) (r : d = E*u)
    (j : x ∈ₘ J) (w : Weight ρ m n A x S) (t : Tallies S d.val T) :
    card T ≤ u := by
  apply (tally_upper pd (w.unit h) t _).mp
  obtain ⟨B,C,f,g,l⟩ := w
  obtain ⟨v,z⟩ := h.law.1.get (f.borel k)
  have le := h.law.mono (IU851.Join.host (model M)) (IU851.Join.sameOmega (model M))
    l z (fun _ v => ((g _).mp v).2)
  intro y
  apply b x (sub_trans (power_spec.mp (a.sub _ j)) (nat_sub _ k))
  refine ⟨B,v,f,z,price_down (h.law.1.pair z).2 (t:=⟨u,d,pd⟩) (le _ y) ?_⟩
  change 1*d ≤ u*E
  rw [one_mul,r,mul_comm]

theorem grid (h : RepresentativeLaw Q' p W ρ) (v : Bank ρ I)
    (k : n ∈ₘ ωₘ) (a : Alphabet m n J)
    (e : 0 < E) (b : ∀ t, Tape t → ¬Heavy ρ (code (⟨1,E,e⟩ : Price M)) m n t)
    (pd : 0 < d) (r : d = E*u) (z : (card I+1)*(u*(d+card J)) ≤ s*s)
    (g : ∀ A T, edge R A T ↔ A ∈ₘ I ∧ Samples ρ m n J d.val A T) :
    Table I R J d.val u s := by
  intro A hi
  obtain ⟨x,i⟩ := v.2 A hi
  obtain ⟨T,t⟩ := samples ρ m n J d.val A
  refine ⟨T,(g _ _).mpr ⟨hi,t⟩,fun U l =>
    ZF.ext fun p' => (((g _ _).mp l).2 p').trans (t p').symm,t.sub,?_,?_⟩
  · intro j u' S c
    obtain ⟨y,w⟩ := weight (m:=m) h k i j
    exact light h k a e b pd r u' w (t.tallies h u' w c)
  have l := totals h a k i pd t (sub_self J) (Rows.all t.sub) (Mass.full h a i)
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (approx_le (h.law.1.pair i).2 pd l) u.nonneg) (card I+1).nonneg) z

