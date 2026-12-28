import IU1077MarkerGeometry
import IU1077LargeMarker
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
    (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

include h hg eq hh line

open Spin

theorem marked_choices {m M : ℕ} (hm : 3 ≤ m) {H : Subgroup L.Q} (mem : g ∈ H)
    {x b c : L.Q} (bc : b ∈ H) (hc : c*x⁻¹ ∈ H)
    (bo : b ∉ axisGroup g) (co : c ∉ axisGroup g)
    (sz : (metric L).span w C δ + (metric L).d 1 b + (metric L).d 1 c +
      (metric L).slack w C δ + (metric L).d 1 g + 1 ≤ M)
    (n : ℕ) (hn : 2*(0+100*(metric L).span w C δ)*(metric L).width δ < n) :
    let P := spinning h hg eq hh line n 0 hn
    ∃ t : L.Q, t*x⁻¹ ∈ H ∧ ∃ f, P.Sequence (metric L) M m f t := by
  let P := spinning h hg eq hh line n 0 hn
  let W := metric L
  let v := fun i : ℕ => if i+1 = m then c else b
  have ex (i : ℕ) : ∃ j : ℕ, let t := g^j*v i
      P.Launch t M ∧ level M m i < P.d 1 1 t ∧
      P.d 1 1 t ≤ level M m i + 4*M ∧ W.d 1 t ≤ level M m i + 4*M := by
    have a : v i ∉ axisGroup g := by unfold v; split <;> assumption
    obtain ⟨j,o,l,r,y,z⟩ := marker_word h hg eq hh line a (M := M)
      (by unfold v; split <;> omega) (level M m i)
    refine ⟨j,launch_transverse h hg eq hh line (by omega : (metric L).span w C δ ≤ M)
      o ?_ z n 0 hn,l,r,y⟩
    have := scale_bound M m
    unfold level at l
    omega
  choose j p using ex
  let z := fun i : ℤ => g^(j (phase m i))*v (phase m i)
  have r : ∀ i, z (i+m) = z i := fun i => by unfold z; rw [phase_period]
  refine ⟨scan z m,?_,_,P.sequence_of_steps W z hm r (fun i => p (phase m i))⟩
  apply final_coset z hm
  · intro i hi
    unfold z v
    rw [phase_at (by omega : i < m),ite_eq_right (by omega)]
    exact mul_mem (pow_mem mem _) bc
  unfold z v
  rw [show phase m ((m:ℤ)-1) = m-1 by
    rw [← show ((m-1:ℕ):ℤ) = (m:ℤ)-1 by omega,phase_at (by omega)],ite_eq_left (by omega),mul_assoc]
  exact mul_mem (pow_mem mem _) hc

end
end IU1077.Cap.Filling
