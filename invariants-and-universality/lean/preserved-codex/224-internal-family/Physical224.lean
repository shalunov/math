import Common224
import Cone
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open InvariantsUniversality.LeastSupports.GoodPrefix
open MeasureTheory Set

class Parity (M : Model.{u}) : Prop where
  start : plus (0 : N M) 0 = 0
  step (i : N M) : plus (S i) (S i) = S (S (plus i i))
  nz : (1 : N M) ≠ 0
  bits (x y : IU823FO.Real M) : Join x y (join x y)

def std (M : Model.{u}) : ℕ → N M
  | 0 => 0
  | i+1 => S (std M i)

def cut (x : IU823FO.Real M) : Tape := fun i => decide (M.mem (std M i).v x.v)

theorem cut_join [Parity M] (x y : IU823FO.Real M) : cut (join x y) = interleave (cut x) (cut y) := by
  have double (n : ℕ) : std M (2*n) = plus (std M n) (std M n) := by
    induction n with
    | zero => exact Parity.start.symm
    | succ n h =>
      rw [Nat.mul_succ]
      change S (S (std M (2*n))) = plus (S (std M n)) (S (std M n))
      rw [h,Parity.step]
  have bit_eq (r s : IU823FO.Real M) (i j : N M) (e : bit r i = bit s j) :
      decide (M.mem i.v r.v) = decide (M.mem j.v s.v) := by
    have a (t : IU823FO.Real M) (n : N M) : M.mem n.v t.v ↔ bit t n = 1 := by
      simp [bit,Ne.symm (Parity.nz (M:=M))]
    simp only [a,e]
  funext n
  let k := n/2
  have h := Parity.bits x y (std M k)
  unfold interleave cut
  split
  · change _ = decide (M.mem (std M k).v x.v)
    have u : std M n = plus (std M k) (std M k) := by rw [← double]; congr 1; omega
    rw [u]; exact bit_eq _ _ _ _ h.1
  · change _ = decide (M.mem (std M k).v y.v)
    have u : std M n = S (plus (std M k) (std M k)) := by rw [← double, ← std]; congr 1; omega
    rw [u]; exact bit_eq _ _ _ _ h.2

theorem cut_null (M : Model.{u}) [Countable M.obj] :
    fair (range (cut (M:=M))) = 0 := by
  let : Countable (IU823FO.Real M) :=
    Function.Injective.countable (f:=IU823FO.Real.v) (by rintro ⟨x,h⟩ ⟨y,k⟩ e; cases e; rfl)
  exact (countable_range _).measure_zero _

theorem no_fair_read (M : Model.{u}) [Countable M.obj] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (r : X → IU823FO.Real M)
    (h : AEMeasurable (fun x => cut (r x)) μ) : μ.map (fun x => cut (r x)) ≠ fair := by
  intro e
  let A := range (cut (M:=M))
  have v : IsProbabilityMeasure fair := by unfold fair; infer_instance
  have meas : A.Countable := by
    let : Countable (IU823FO.Real M) :=
      Function.Injective.countable (f:=IU823FO.Real.v) (by rintro ⟨x,h⟩ ⟨y,k⟩ e; cases e; rfl)
    exact countable_range _
  have hr : Aᶜ ∈ MeasureTheory.ae fair := by
    rw [mem_ae_iff,compl_compl]; exact cut_null M
  have hm : A ∈ MeasureTheory.ae fair := by
    rw [← e]
    rw [mem_ae_iff,Measure.map_apply_of_aemeasurable h meas.measurableSet.compl]
    have a : (fun x => cut (r x)) ⁻¹' Aᶜ = ∅ := by
        ext x; exact iff_of_false (fun k => k ⟨r x,rfl⟩) id
    rw [a,measure_empty]
  obtain ⟨x,hx,kx⟩ := (Filter.eventually_mem_set.mpr hr |>.and
    (Filter.eventually_mem_set.mpr hm)).exists
  exact hx kx

end IU224
