import Forward.Cut
import Forward.Move
import Forward.Pool

open Function Set Part MeasureTheory
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

local instance reflectWords : MeasurableSpace (List Bool) := ⊤

private abbrev Key := Σ m : ℕ, Fin m × (Fin m → ℕ) × (Fin m → Fin 4 → Fin m) × ℕ

private theorem uniform_tests (b : Tape) (i : Key) :
    ∃ D : State.Tests i.1, (∀ j k, DenseWords (D j k)) ∧
      ∀ s : State i.1, i.2.2.1 i.2.1 = 0 →
        (∀ a, i.2.2.1 a < i.2.2.2.2 → ∀ j, i.2.2.1 (i.2.2.2.1 a j) ≤ i.2.2.1 a + 1) →
        State.admissible i.2.2.1 i.2.2.2.1 i.2.2.2.2 D s →
        ¬ ActualTotalRecursiveIn {physicalTapeOracle (State.out b i.2.1 i.2.2.2.2 s)}
          (fun k => (s.words 0 k).length) := by
  classical
  obtain ⟨m,root,r,next,n⟩ := i
  dsimp only
  by_cases h : r root = 0 ∧ ∀ a, r a < n → ∀ j, r (next a j) ≤ r a + 1
  · obtain ⟨D,hD,hd⟩ := State.separating_tests r next b root n h.1 h.2
    exact ⟨D,hD,fun s _ _ => hd s⟩
  · exact ⟨fun _ _ _ => True,fun _ _ x L => ⟨x,L,le_rfl,fun _ _ _ => rfl,fun _ _ => trivial⟩,
      fun _ a c => (h ⟨a,c⟩).elim⟩

theorem all_frames (b : Tape) :
    ∃ g : Tape → PrefixName, Measurable g ∧
      ∀ (m : ℕ) (root : Fin m) (r : Fin m → ℕ) (next : Fin m → Fin 4 → Fin m) (n : ℕ)
        (a : Fin (m+1) → Tape) (payload : Fin m → Tape), Injective a → r root = 0 →
        (∀ i, r i < n → ∀ j, r (next i j) ≤ r i + 1) →
        let s : State m := ⟨g ∘ a,payload⟩
        s.compatible r next n →
        ¬ ActualTotalRecursiveIn {physicalTapeOracle (s.out b root n)}
          (fun k => (g (a 0) k).length) := by
  classical
  let D := fun i : Key => (uniform_tests b i).choose
  let : Nonempty Key := ⟨⟨1,0,fun _ => 0,fun _ _ => 0,0⟩⟩
  obtain ⟨g,hg,hd⟩ := pool (I := Key × ℕ × ℕ) (fun i => i.1.1 + 1)
    (fun i => D i.1 i.2.1 i.2.2) (fun i => (uniform_tests b i.1).choose_spec.1 _ _)
  refine ⟨g,hg,?_⟩
  intro m root r next n a payload ha hr hn s hc
  let i : Key := ⟨m,root,r,next,n⟩
  exact (uniform_tests b i).choose_spec.2 s hr hn ⟨hc,fun j k => hd (i,j,k) a ha⟩

def orbitBall (x : FreeTwoNames) : ℕ → Set FreeTwoNames
  | 0 => {x}
  | n+1 => orbitBall x n ∪ ⋃ j, freeTwoFourMove j '' orbitBall x n

theorem orbitBall_finite (x : FreeTwoNames) (n : ℕ) : (orbitBall x n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact ih.union (Set.finite_iUnion fun j => ih.image (freeTwoFourMove j))

theorem orbitBall_mono (x : FreeTwoNames) : Monotone (orbitBall x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem orbitBall_in_orbit (x y : FreeTwoNames) (n : ℕ) (h : y ∈ orbitBall x n) :
    freeTwoShiftOrbit x y := by
  induction n generalizing y with
  | zero =>
    have hy : y = x := h
    exact hy.symm ▸ freeTwoShiftOrbit_equivalence.refl x
  | succ n ih =>
    rw [orbitBall] at h
    rcases h with h|h
    · exact ih y h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    obtain ⟨z,hz,rfl⟩ := hj
    exact freeTwoShiftOrbit_equivalence.trans (ih z hz) (freeTwoFourMove_in_orbit z j)

theorem actual_frame (x y : FreeTwoNames) (hxy : ¬ freeTwoShiftOrbit x y) (n : ℕ) :
    ∃ (m : ℕ) (root : Fin m) (r : Fin m → ℕ) (next : Fin m → Fin 4 → Fin m)
      (u : Fin (m+1) → FreeTwoNames), Injective u ∧ u 0 = y ∧ u root.succ = x ∧ r root = 0 ∧
      (∀ i, r i < n → ∀ j, r (next i j) ≤ r i + 1) ∧
      (∀ i, r i < n → ∀ j, u (next i j).succ = freeTwoFourMove j (u i.succ)) := by
  classical
  let := (orbitBall_finite x n).fintype
  let m := Fintype.card (orbitBall x n)
  let e : (orbitBall x n) ≃ Fin m := Fintype.equivFin _
  have hx : x ∈ orbitBall x n := (orbitBall_mono x (Nat.zero_le n)) (show x ∈ orbitBall x 0 from rfl)
  let root := e ⟨x,hx⟩
  let z := fun i : Fin m => (e.symm i).val
  have hz : z root = x := by simp [z,root]
  let u := Fin.cases (motive := fun _ : Fin (m+1) => FreeTwoNames) y z
  have ui : Injective u := by
    have hy (i : Fin m) : z i ≠ y := by
      intro he
      apply hxy
      rw [← he]
      exact orbitBall_in_orbit x _ n (e.symm i).property
    intro i j he
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [u] at he ⊢
    · exact (hy _ he.symm).elim
    · exact (hy _ he).elim
    · exact e.symm.injective (Subtype.ext he)
  have hex (i : Fin m) : ∃ k, z i ∈ orbitBall x k := ⟨n,(e.symm i).property⟩
  let r (i : Fin m) := Nat.find (hex i)
  have hr : r root = 0 := Nat.eq_zero_of_le_zero
    (Nat.find_min' (hex root) (show z root ∈ orbitBall x 0 from hz))
  let next (i : Fin m) (j : Fin 4) :=
    if h : freeTwoFourMove j (z i) ∈ orbitBall x n then e ⟨_,h⟩ else root
  have step (i : Fin m) (hi : r i < n) (j : Fin 4) :
      r (next i j) ≤ r i+1 ∧ z (next i j) = freeTwoFourMove j (z i) := by
    have hstep : freeTwoFourMove j (z i) ∈ orbitBall x (r i+1) := by
      rw [orbitBall]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,z i,Nat.find_spec (hex i),rfl⟩)
    have he : z (next i j) = freeTwoFourMove j (z i) := by
      have h := orbitBall_mono x (show r i + 1 ≤ n from hi) hstep
      simp only [next,dite_eq_left h,z,Equiv.symm_apply_apply]
    exact ⟨Nat.find_min' (hex _) (he.symm ▸ hstep),he⟩
  exact ⟨m,root,r,next,u,ui,rfl,by simpa [u] using hz,hr,
    fun i hi j => (step i hi j).1,fun i hi j => by simpa [u] using (step i hi j).2⟩

private theorem length_transport {x y : Tape} {f : ℕ → ℕ}
    (h : ActualTotalRecursiveIn {physicalTapeOracle x} f) (hxy : physicalTapeReducesTo x y) :
    ActualTotalRecursiveIn {physicalTapeOracle y} f := by
  open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic in
    obtain ⟨u,hu⟩ := recursiveIn_denoted (fun n => (y n).toNat) hxy
    obtain ⟨c,hc⟩ := recursiveIn_denoted (fun n => (x n).toNat) h
    have ht := denote_recursiveIn (fun n => (y n).toNat) (substituteOracleExpr u c)
    rw [denote_substituteOracleExpr _ _ _ hu,hc] at ht
    exact ht

theorem actual_reflection (b : Tape) :
    ∃ seed : FreeTwoNames → PrefixName, Measurable seed ∧
      ∀ x y, ¬ freeTwoShiftOrbit x y → ∀ n : ℕ,
        ¬ nativeTapeLe (nativePaddedOrbitalTape b seed freeTwoFourMove y)
          ((exactNativeJump^[n]) (nativePaddedOrbitalTape b seed freeTwoFourMove x)) := by
  obtain ⟨g,hg,hFrame⟩ := all_frames b
  obtain ⟨ρ,hρ,hi⟩ := exists_measurable_injective_freeTwo_label
  let seed := g ∘ ρ
  refine ⟨seed,hg.comp hρ,?_⟩
  intro x y hxy n h
  obtain ⟨m,root,r,next,u,hu,hy,hx,hr,hn,hm⟩ := actual_frame x y hxy (n+1)
  let a := ρ ∘ u
  let payload := fun i : Fin m => orbitalNodePayload seed freeTwoFourMove (u i.succ)
  let s : State m := ⟨g ∘ a,payload⟩
  have read (i : Fin m) : s.tape i = orbitalNodeTape seed freeTwoFourMove (u i.succ) := by
    funext k
    unfold orbitalNodeTape
    rw [recursiveJumpTape]
    rfl
  have hc : s.compatible r next (n+1) := by
    intro i hi k
    rw [read,hm i hi]
    rfl
  have H : ¬ ActualTotalRecursiveIn {physicalTapeOracle (s.out b root (n+1))}
      (fun k => (g (a 0) k).length) := hFrame m root r next (n+1) a payload (hi.comp hu) hr hn hc
  have hout : s.out b root (n+1) =
      exactNativeJump ((exactNativeJump^[n]) (nativePaddedOrbitalTape b seed freeTwoFourMove x)) := by
    rw [State.out, read, hx, Function.iterate_succ_apply']
    rfl
  have he : g (a 0) = seed y := by simp [a,hy,seed]
  rw [hout,he] at H
  apply H
  apply length_transport (jumpCode_lengths (seed y) (orbitalNodePayload seed freeTwoFourMove y))
  apply exactNativeJump_mono
  exact physicalTapeReducesTo_trans (orbitalNode_unpaddedJ_reduces seed freeTwoFourMove y)
    (physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces b _) h)

end InvariantsUniversality.SmoothFiber9416.SharpUpper
#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actual_reflection
