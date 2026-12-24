import IUPrimeExtensionInnerIdeal

open Set Function MeasureTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

def finiteIdeal : BitIdeal ℕ where
  sets := {s | s.Finite}
  empty_mem := finite_empty
  mono_mem := fun h ht => ht.subset h
  union_mem := fun h k => h.union k

theorem finiteIdeal_proper : finiteIdeal.Proper := Set.infinite_univ
theorem finiteIdeal_containsFinite : finiteIdeal.ContainsFinite := fun _ h=>h

theorem finiteIdeal_borel : finiteIdeal.Borel := by
  have e : finiteIdeal.codes = {x : Cantor | ∃ n : ℕ,∀ k : ℕ, n≤k → x k ≠ true} := by
    ext x
    change (bitsSupport x).Finite ↔ _
    have h := not_congr (nat_infinite_iff (bitsSupport x))
    push Not at h
    simpa only [Set.Infinite,not_not,bitsSupport,mem_ofPred_eq] using h
  rw [BitIdeal.Borel,e]
  exact (Measurable.exists fun n=>Measurable.forall fun k=>
    (measurable_const (a:=n≤k)).imp
      (((measurable_pi_apply k : Measurable (fun x : Cantor=>x k)).eq_const true).not)).setOf

def badBlockRows (J : ℕ → BitIdeal ℕ) (s : Set ℕ) : Set ℕ :=
  {n | blockBits s n ∉ (J n).sets}

def composeBlocks (I : BitIdeal ℕ) (J : ℕ→BitIdeal ℕ) : BitIdeal ℕ where
  sets := {s | badBlockRows J s ∈ I.sets}
  empty_mem := by
    change badBlockRows J ∅ ∈ I.sets
    have eq : badBlockRows J ∅ = ∅ := by
      ext n
      simp only [badBlockRows,blockBits,mem_ofPred_eq,mem_empty_iff_false,ofPred_false,
        (J n).empty_mem,not_true_eq_false]
    rw [eq]
    exact I.empty_mem
  mono_mem := by
    intro S T h ht
    exact I.mono_mem (fun n hn hx=>hn ((J n).mono_mem (blockBits_mono h n) hx)) ht
  union_mem := by
    intro S T h k
    apply I.mono_mem _ (I.union_mem h k)
    intro n hu
    change (blockBits S n ∪ blockBits T n) ∉ (J n).sets at hu
    change blockBits S n ∉ (J n).sets ∨ blockBits T n ∉ (J n).sets
    by_contra! hn
    exact hu ((J n).union_mem hn.1 hn.2)

theorem composeBlocks_proper {I : BitIdeal ℕ} {J : ℕ→BitIdeal ℕ}
    (hi : I.Proper) (hj : ∀ n,(J n).Proper) : (composeBlocks I J).Proper := by
  have e : badBlockRows J univ = univ := eq_univ_of_forall (fun n=>hj n)
  change badBlockRows J univ ∉ I.sets
  rw [e]
  exact hi

theorem composeBlocks_containsFinite {I : BitIdeal ℕ} {J : ℕ→BitIdeal ℕ}
    (hi : I.ContainsFinite) : (composeBlocks I J).ContainsFinite := by
  intro s hs
  change badBlockRows J s ∈ I.sets
  apply hi
  have e : badBlockRows J s ⊆ (fun i : ℕ=>i.unpair.1) '' s := by
    intro n hn
    by_contra! hz
    have he : blockBits s n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      apply hz
      exact ⟨Nat.pair n k,hk,by simp⟩
    exact hn (he ▸ (J n).empty_mem)
  exact (hs.image _).subset e

theorem composeBlocks_borel {I : BitIdeal ℕ} {J : ℕ→BitIdeal ℕ}
    (hi : I.Borel) (hj : ∀ n,(J n).Borel) : (composeBlocks I J).Borel := by
  let row (n : ℕ) (x : Cantor) : Cantor := fun k=>x (Nat.pair n k)
  have hr (n : ℕ) : Measurable (row n) := Measurable.of_eval (fun k =>
    measurable_pi_apply (Nat.pair n k))
  let g : Cantor→Cantor := fun x=> boolCode (badBlockRows J (bitsSupport x))
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro n
    apply measurable_bit_code
    have e : {x : Cantor | n∈badBlockRows J (bitsSupport x)} = (row n ⁻¹' (J n).codes)ᶜ := rfl
    rw [e]
    exact ((hr n) (hj n)).compl
  have e : (composeBlocks I J).codes = g ⁻¹' I.codes := by
    ext x
    change badBlockRows J (bitsSupport x) ∈ I.sets ↔ bitsSupport (g x) ∈ I.sets
    simp [g]
  rw [BitIdeal.Borel,e]
  exact hg hi

theorem BitIdeal.not_compl_of_mem {Ω : Type*} {I : BitIdeal Ω} (hI : I.Proper)
    {S : Set Ω} (h : S ∈ I.sets) : Sᶜ ∉ I.sets := by
  intro hc
  apply hI
  simpa only [union_compl_self] using I.union_mem h hc

structure BitRealizer (A : Set Cantor) where
  ideal : BitIdeal ℕ
  proper : ideal.Proper
  borel : ideal.Borel
  tape : Cantor → Cantor
  continuous_tape : Continuous tape
  accepted : ∀ x∈A,bitsSupport (tape x) ∈ ideal.sets
  rejected : ∀ x∉A,(bitsSupport (tape x))ᶜ ∈ ideal.sets

namespace BitRealizer

theorem exact_test {A : Set Cantor} (R : BitRealizer A)
    {J : BitIdeal ℕ} (hJ : J.Proper) (inc : R.ideal.sets ⊆ J.sets) :
    A = R.tape ⁻¹' J.codes := by
  ext x
  constructor
  · exact fun hx=>inc (R.accepted x hx)
  · intro hx
    by_contra hn
    change bitsSupport (R.tape x) ∈ J.sets at hx
    exact (BitIdeal.not_compl_of_mem hJ (inc (R.rejected x hn))) (by simpa only [compl_compl] using hx)

def compl {A : Set Cantor} (R : BitRealizer A) : BitRealizer Aᶜ where
  ideal := R.ideal
  proper := R.proper
  borel := R.borel
  tape := fun x i => !R.tape x i
  continuous_tape := continuous_pi (fun i =>
    (continuous_of_discreteTopology : Continuous Bool.not).comp
      ((continuous_apply i).comp R.continuous_tape))
  accepted := by
    intro x h
    have e : bitsSupport (fun i => !R.tape x i) = (bitsSupport (R.tape x))ᶜ := by
      ext i
      change (!R.tape x i) = true ↔ R.tape x i ≠ true
      cases R.tape x i <;> decide
    rw [e]
    exact R.rejected x h
  rejected := by
    intro x h
    have e : (bitsSupport (fun i => !R.tape x i))ᶜ = bitsSupport (R.tape x) := by
      ext i
      change (!R.tape x i) ≠ true ↔ R.tape x i = true
      cases R.tape x i <;> decide
    rw [e]
    exact R.accepted x (not_not.mp h)

noncomputable def union {A B : Set Cantor} (P : BitRealizer A) (Q : BitRealizer B) :
    BitRealizer (A∪B) := by
  let tape (x : Cantor) (i : ℕ) := P.tape x i.unpair.1 && Q.tape x i.unpair.2
  have ct : Continuous tape := by
    apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology : Continuous (fun p : Bool × Bool=>p.1 && p.2)).comp
      (((continuous_apply i.unpair.1).comp P.continuous_tape).prodMk
       ((continuous_apply i.unpair.2).comp Q.continuous_tape))
  let I := composeBlocks P.ideal (fun _=>Q.ideal)
  have real_row (x : Cantor) (n : ℕ) :
      blockBits (bitsSupport (tape x)) n =
        if P.tape x n = true then bitsSupport (Q.tape x) else ∅ := by
    ext k
    cases h : P.tape x n <;> simp [blockBits,bitsSupport,tape,h]
  refine ⟨I,composeBlocks_proper P.proper (fun _=>Q.proper),
    composeBlocks_borel P.borel (fun _=>Q.borel),tape,ct,?_,?_⟩
  · intro x hx
    change badBlockRows (fun _=>Q.ideal) (bitsSupport (tape x)) ∈ P.ideal.sets
    rcases hx with h|h
    · apply P.ideal.mono_mem _ (P.accepted x h)
      intro n hn
      change P.tape x n = true
      by_contra h'
      exact hn (by simpa [real_row,h'] using Q.ideal.empty_mem)
    · apply P.ideal.mono_mem _ P.ideal.empty_mem
      intro n hn
      have h' := Q.accepted x h
      change blockBits (bitsSupport (tape x)) n ∉ Q.ideal.sets at hn
      rw [real_row] at hn
      split at hn
      · exact (hn h').elim
      · exact (hn Q.ideal.empty_mem).elim
  · intro x hx
    obtain ⟨ha,hb⟩ := not_or.mp hx
    change badBlockRows (fun _=>Q.ideal) (bitsSupport (tape x))ᶜ ∈ P.ideal.sets
    apply P.ideal.mono_mem _ (P.rejected x ha)
    intro n hn
    change P.tape x n ≠ true
    intro h
    apply hn
    have q : blockBits (bitsSupport (tape x))ᶜ n = (bitsSupport (Q.tape x))ᶜ := by
      change (blockBits (bitsSupport (tape x)) n)ᶜ = _
      rw [real_row,ite_eq_left h]
    rw [q]
    exact Q.rejected x hb

end BitRealizer
end InvariantsUniversality.PrimeExtension
