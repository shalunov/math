import PFJ.Degrees
import Martin.Computability.OracleSimulation

open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open Martin.Computability Martin.Computability.OracleSimulation
open IUA41 Encodable Filter
open scoped Topology Classical

namespace PFJ
namespace RelativeCode

def state (t : Cantor) (m : ℕ) := encode (oraclePrefix (tapeNat t) m)

lemma read_state {x y : Cantor} {i m : ℕ} (h : state x m = state y m) (hi : i < m) :
    x i = y i := by
  have he : oraclePrefix (tapeNat x) m = oraclePrefix (tapeNat y) m := encode_injective h
  have hp := congrArg (fun L : List ℕ ↦ L[i]?) he
  simp [oraclePrefix, List.getElem?_range hi, tapeNat] at hp
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem local_read {g : Cantor → Cantor} {A : Set Cantor} (h : ContinuousOn g A)
    (t : Cantor) (ht : t ∈ A) (n : ℕ) :
    ∃ m, ∀ y ∈ A, state y m = state t m → g y n = g t n := by
  by_contra! hn
  choose y hy he hne using hn
  have hconv : Tendsto y atTop (𝓝 t) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    exact tendsto_const_nhds.congr'
      ((eventually_gt_atTop i).mono fun m hm ↦ (read_state (he m) hm).symm)
  have hconv' : Tendsto y atTop (𝓝[A] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall hy⟩
  have hout : Tendsto (fun m ↦ g (y m) n) atTop (𝓝 (g t n)) :=
    ((continuous_apply n).tendsto (g t)).comp ((h t ht).tendsto.comp hconv')
  have hh : ∀ᶠ m in atTop, g (y m) n = g t n :=
    hout ((isOpen_discrete ({g t n} : Set Bool)).mem_nhds rfl)
  obtain ⟨m, hm⟩ := hh.exists
  exact hne m hm

/-- A set bit certifies a relative read on the entire given domain. -/
noncomputable def code (g : Cantor → Cantor) (A : Set Cantor) : Cantor :=
  fun i ↦ decide (∀ y ∈ A,
    state y i.unpair.2.unpair.1.unpair.1 = i.unpair.2.unpair.1.unpair.2 →
      tapeNat (g y) i.unpair.1 = i.unpair.2.unpair.2)

def key (t : Cantor) (n m b : ℕ) := Nat.pair n (Nat.pair (Nat.pair m (state t m)) b)

theorem certified (g : Cantor → Cantor) (A : Set Cantor) (t : Cantor) (n m b : ℕ) :
    tapeNat (code g A) (key t n m b) = 1 ↔
      ∀ y ∈ A, state y m = state t m → tapeNat (g y) n = b := by
  simp [code, tapeNat, key]

def test (c t : Cantor) (n s : ℕ) : Option ℕ :=
  if tapeNat c (key t n s.unpair.1 s.unpair.2) = 1 then some s.unpair.2 else none

theorem test_recursive {c t : Cantor} (h : ActualTuringLe c t) :
    Nat.RecursiveIn (tapeOracle t)
      (fun i ↦ Part.some (encode (test c t i.unpair.1 i.unpair.2))) := by
  have hn := total_primrec (O := tapeOracle t) (Primrec.fst.comp Primrec.unpair)
  have hm := total_primrec (O := tapeOracle t)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hb := total_primrec (O := tapeOracle t)
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hk := total_pair hn (total_pair (total_pair hm
    (total_comp (prefix_recursive (tapeNat t)) hm)) hb)
  have he := Primrec.encode.comp (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.unpair)) (Primrec.const none))
  exact (total_comp (total_primrec he) (total_pair (total_comp (f := tapeNat c) h hk) hb)).of_eq
    (fun _ ↦ by
      simp [test, key, state]
      split
      · rename_i heq
        exact (ite_eq_left heq).symm
      · rename_i heq
        exact (ite_eq_right heq).symm)

end RelativeCode

open RelativeCode

/-- Relative continuity on an arbitrary set suffices for one fixed code.
Above the degree of that code, the input tape itself computes the output. -/
theorem relative_code (g : Cantor → Cantor) (A : Set Cantor) (h : ContinuousOn g A) :
    ∃ s : Degree, ∀ t ∈ A, s ≼ actualDegree t → ActualTuringLe (g t) t := by
  refine ⟨actualDegree (code g A), fun t ht hct ↦ ?_⟩
  apply total_search (test_recursive ((below_real _ _).mp hct)) (tapeNat (g t))
  · intro n s a ha
    unfold test at ha
    split at ha
    case isFalse => simp at ha
    case isTrue he =>
      have he' := (certified g A t n _ _).mp he t ht rfl
      exact (Option.some.inj (Option.mem_def.mp ha)).symm.trans he'.symm
  · intro n
    obtain ⟨m, hm⟩ := local_read h t ht n
    have hk : tapeNat (code g A) (key t n m (tapeNat (g t) n)) = 1 :=
      (certified _ _ _ _ _ _).mpr (fun y hy he ↦ congrArg Bool.toNat (hm y hy he))
    exact ⟨Nat.pair m (tapeNat (g t) n), tapeNat (g t) n, by simp [test, hk]⟩

end PFJ
