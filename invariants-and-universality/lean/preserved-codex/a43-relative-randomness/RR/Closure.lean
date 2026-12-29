import RR.Tests
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport
namespace RR.Enum
noncomputable section
open scoped Classical

theorem Test.uniform {P : ℕ → Prop} (h : ∀ O, Semi O P) : Test (fun _ i => P i) :=
  ⟨fun _ _ g => ⟨∅,by simp,fun _ _ => g⟩,fun O _ _ => (h O).sub .right⟩

theorem Test.small {f : ℕ → ℕ} {P : Record → ℕ → ℕ → Prop}
    (h : Test (fun X n => P X n.unpair.1 n.unpair.2)) (hf : Num f) :
    Test (fun X i => ∀ j ∈ mask (f i), P X i j) := by
  apply (test_all (U:=fun X i j => ¬j ∈ mask (f i) ∨ P X i j) hf
    ((test_check (fun O => (bit ((hf O).comp .left) .right).not)).or h)).congr
  intro X i
  exact ⟨fun w j hj => (w _ (mask_bound _ _ hj)).resolve_left (not_not.mpr hj),
    fun w j _ => or_iff_not_imp_left.mpr fun q => w _ (not_not.mp q)⟩

/-- A family of queries can be passed to an enumeration operator, uniformly in i. -/
theorem Operator.query {P : Record → ℕ → ℕ → Prop} {F : Record → Record}
    (h : Operator F) {g : ℕ → ℕ} (hg : Num g)
    (t : Test (fun X p => P X p.unpair.1 p.unpair.2)) :
    Test (fun X i => g i ∈ F {j | P X i j}) := by
  obtain ⟨T,d,e⟩ := (listed_iff _).mpr h
  simp only [e,Set.subset_def,Set.mem_ofPred_eq]
  apply test_ex
  apply Test.and ((Test.uniform d).sub fun O => .pair .right ((hg O).comp .left))
  apply Test.small _ (fun _ => .right)
  simpa only [Nat.unpair_pair] using t.sub (fun _ => .pair (projL .left) .right)

theorem Operator.mono {F : Record → Record} (h : Operator F) : Monotone F :=
  fun _ _ u k p => (h.1 k).up u p

def seq (d n : ℕ) := ((fun k : ℕ => k.unpair.2)^[n] d).unpair.1

@[simp] theorem seq_zero (d : ℕ) : seq d 0 = d.unpair.1 := rfl
@[simp] theorem seq_succ (d n : ℕ) : seq d (n+1) = seq d.unpair.2 n := by
  simp only [seq,Function.iterate_succ_apply]

theorem seq_num {f g : ℕ → ℕ} (u : Num f) (v : Num g) : Num (fun i => seq (f i) (g i)) :=
  fun O => projL (loop (fun i n => (fun k : ℕ => k.unpair.2)^[n] i)
    (fun _ _ z => z.unpair.2) .id (projR (projR .right))
    (fun _ _ => Function.iterate_succ_apply' _ _ _) (u O) (v O))

def chain (F : Record → Record) (d n : ℕ) :=
  seq d n = 0 ∧ ∀ j < n, mask (seq d j) ⊆ F (mask (seq d (j+1)))

theorem chain_sound {F : Record → Record} (h : Operator F) {n d : ℕ} (g : chain F d n) :
    mask (seq d 0) ⊆ (F^[n]) ∅ := by
  induction n generalizing d with
  | zero => rw [g.1]; simp [mask]
  | succ n ih =>
    have a : chain F d.unpair.2 n :=
      ⟨by rw [← seq_succ];exact g.1,fun j hj => by simpa using g.2 (j+1) (by omega)⟩
    rw [Function.iterate_succ_apply']
    exact (g.2 0 (by omega)).trans (h.mono (by simpa using ih a))

theorem chain_complete {F : Record → Record} (h : Operator F) (n : ℕ)
    (s : Finset ℕ) (u : (s : Set ℕ) ⊆ (F^[n]) ∅) :
    ∃ d, chain F d n ∧ mask (seq d 0) = (s : Set ℕ) := by
  induction n generalizing s with
  | zero =>
    have e : (s : Set ℕ) = ∅ := Set.eq_empty_of_subset_empty u
    exact ⟨0,⟨rfl,by simp⟩,by rw [e];simp [mask]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at u
    obtain ⟨w,b,g⟩ := finite_witness (P:=fun k Y => k ∈ F Y) s h.1
      ((F^[n]) ∅) (fun _ hi => u hi)
    obtain ⟨d,e,q⟩ := ih w b
    obtain ⟨r,hr⟩ := finite_mask s
    refine ⟨Nat.pair r d,⟨by simpa using e.1,fun j hj => ?_⟩,by simpa using hr⟩
    cases j with
    | zero =>
      rw [seq_succ,Nat.unpair_pair,q,seq_zero,Nat.unpair_pair,hr]
      exact fun i hi => g _ (Set.Subset.refl _) i hi
    | succ j => simpa using e.2 j (by omega)

def closure (F : Record → Record) : Record := ⋃ n : ℕ, (F^[n]) ∅

theorem closure_iff {F : Record → Record} (h : Operator F) (i : ℕ) :
    i ∈ closure F ↔ ∃ n d, chain F d n ∧ i ∈ mask (seq d 0) := by
  rw [closure,Set.mem_iUnion]
  constructor
  · rintro ⟨n,u⟩
    obtain ⟨d,a,e⟩ := chain_complete h n {i} (by simpa using u)
    exact ⟨n,d,a,by rw [e];simp⟩
  exact fun ⟨n,_,a,p⟩ => ⟨n,chain_sound h a p⟩

theorem closure_fixed {F : Record → Record} (h : Operator F) : F (closure F) = closure F := by
  have m : Monotone (fun n : ℕ => (F^[n]) (∅ : Record)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply]
    exact (h.mono.iterate n) (Set.empty_subset _)
  apply Set.Subset.antisymm
  · intro k hk
    obtain ⟨s,hs,g⟩ := h.1 _ _ hk
    have step (i : ℕ) : ∃ n, i ∈ s → i ∈ (F^[n]) ∅ := by
      by_cases hi : i ∈ s
      · obtain ⟨n,u⟩ := Set.mem_iUnion.mp (hs hi)
        exact ⟨n,fun _ => u⟩
      exact ⟨0,fun a => False.elim (hi a)⟩
    choose f hf using step
    refine Set.mem_iUnion.mpr ⟨s.sup f+1,?_⟩
    rw [Function.iterate_succ_apply']
    exact g _ (fun i hi => m (Finset.le_sup (f:=f) hi) (hf _ hi))
  intro k hk
  obtain ⟨n,hk⟩ := Set.mem_iUnion.mp hk
  cases n with
  | zero => exact False.elim hk
  | succ n =>
    rw [Function.iterate_succ_apply'] at hk
    exact h.mono (Set.subset_iUnion (fun j => (F^[j]) ∅) n) hk

theorem closure_test {F : Record → Record} (h : Operator F) :
    Test (fun _ k => k ∈ closure F) := by
  simp only [closure_iff h,chain,Set.subset_def]
  apply test_ex
  apply test_ex
  apply Test.and _ (test_check fun _ => bit (projL .right) (projL .left))
  apply Test.and (test_check fun O =>
    Check.eq (seq_num (fun _ => .right) (fun _ => projR .left) O) (.const 0))
  apply test_all (fun _ => projR .left)
  apply Test.small _ (seq_num (fun _ => projR .left) (fun _ => .right))
  apply h.query (fun _ => .right)
  exact test_check fun O => bit
    (seq_num (fun _ => projR (projL (projL .left)))
      (fun _ => .sum (projR (projL .left)) (.const 1)) O) .right

end
end RR.Enum
