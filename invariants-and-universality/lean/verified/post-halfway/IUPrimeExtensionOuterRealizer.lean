import IUPrimeExtensionBitRealizer

open Set Function MeasureTheory Topology
open scoped Classical
namespace InvariantsUniversality.PrimeExtension
namespace BitRealizer

noncomputable def prefixCenter (n : ℕ) (w : PrimeWord n) : Cantor :=
  fun i => if h:i<n then w ⟨i,h⟩ else false

theorem prefixCenter_cylinder (n : ℕ) (x : Cantor) :
    PiNat.cylinder (prefixCenter n (wordRead n x)) n = PiNat.cylinder x n := by
  apply PiNat.mem_cylinder_iff_eq.mp
  intro i hi
  simp [prefixCenter,wordRead,hi]

noncomputable def ofOpen {A : Set Cantor} (ha : IsOpen A) : BitRealizer A := by
  let read (x : Cantor) (n : ℕ) :=
    decide (¬ (PiNat.cylinder (prefixCenter n (wordRead n x)) n ⊆ A))
  have hc : Continuous read := by
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology : Continuous
      (fun w : PrimeWord n => (decide (¬ PiNat.cylinder (prefixCenter n w) n ⊆ A) : Bool))).comp
        (continuous_wordRead n)
  have h (x : Cantor) (n : ℕ) :
      read x n = true ↔ ¬ PiNat.cylinder x n ⊆ A := by simp [read,prefixCenter_cylinder]
  refine ⟨finiteIdeal,finiteIdeal_proper,finiteIdeal_borel,read,hc,?_,?_⟩
  · intro x hx
    obtain ⟨_,⟨z,n,rfl⟩,hz,hs⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx ha
    have e := PiNat.mem_cylinder_iff_eq.mp hz
    change (bitsSupport (read x)).Finite
    apply (Set.finite_lt_nat n).subset
    intro k hk
    by_contra! hn
    have inc : PiNat.cylinder x k ⊆ A := (PiNat.cylinder_anti _ (Nat.le_of_not_lt hn)).trans (e.symm ▸ hs)
    exact (h x k).mp hk inc
  · intro x hx
    change ((bitsSupport (read x))ᶜ).Finite
    have e : bitsSupport (read x) = univ :=
      eq_univ_of_forall (fun n => (h x n).mpr (fun g=>hx (g (PiNat.self_mem_cylinder _ _))))
    simp [e]

noncomputable def eventual {A : Set Cantor} {S : ℕ→Set Cantor}
    (R : ∀ n,BitRealizer (S n))
    (hin : ∀ x∈A,∃ N,∀ n≥N,x∈S n)
    (hout : ∀ x∉A,∃ N,∀ n≥N,x∉S n) : BitRealizer A := by
  let J (n : ℕ) := (R n).ideal
  let tape (x : Cantor) (i : ℕ) := (R i.unpair.1).tape x i.unpair.2
  have hc : Continuous tape := continuous_pi (fun i=>
    (continuous_apply i.unpair.2).comp (R i.unpair.1).continuous_tape)
  have hread (x : Cantor) (n : ℕ) : blockBits (bitsSupport (tape x)) n =
      bitsSupport ((R n).tape x) := by
    ext k
    change (R (Nat.unpair (Nat.pair n k)).1).tape x (Nat.unpair (Nat.pair n k)).2 = true ↔ _
    rw [Nat.unpair_pair]
    rfl
  have hreadc (x : Cantor) (n : ℕ) : blockBits (bitsSupport (tape x))ᶜ n =
      (bitsSupport ((R n).tape x))ᶜ := by
    change (blockBits (bitsSupport (tape x)) n)ᶜ = _
    rw [hread]
  refine ⟨composeBlocks finiteIdeal J,composeBlocks_proper finiteIdeal_proper
    (fun n=>(R n).proper),composeBlocks_borel finiteIdeal_borel (fun n=>(R n).borel),
    tape,hc,?_,?_⟩
  · intro x hx
    obtain ⟨N,hN⟩ := hin x hx
    change (badBlockRows J (bitsSupport (tape x))).Finite
    apply (Set.finite_lt_nat N).subset
    intro k hk
    by_contra! hn
    apply hk
    rw [hread]
    exact (R k).accepted x (hN k (Nat.le_of_not_lt hn))
  · intro x hx
    obtain ⟨N,hN⟩ := hout x hx
    change (badBlockRows J (bitsSupport (tape x))ᶜ).Finite
    apply (Set.finite_lt_nat N).subset
    intro k hk
    by_contra! hn
    apply hk
    rw [hreadc]
    exact (R k).rejected x (hN k (Nat.le_of_not_lt hn))

def finiteInitial (S : ℕ→Set Cantor) : ℕ→Set Cantor
  | 0 => S 0
  | n+1 => finiteInitial S n ∪ S (n+1)

theorem finiteInitial_mono (S : ℕ→Set Cantor) : Monotone (finiteInitial S) :=
  monotone_nat_of_le_succ (fun _=>subset_union_left)

theorem subset_finiteInitial (S : ℕ→Set Cantor) (n : ℕ) : S n ⊆ finiteInitial S n := by
  cases n with
  | zero => exact Subset.rfl
  | succ _ => exact subset_union_right

theorem finiteInitial_subset_union (S : ℕ→Set Cantor) (n : ℕ) :
    finiteInitial S n ⊆ ⋃ n,S n := by
  induction n with
  | zero => exact subset_iUnion S 0
  | succ n ih => exact union_subset ih (subset_iUnion S (n+1))

noncomputable def ofCountableUnion (S : ℕ→Set Cantor) (R : ∀ n,BitRealizer (S n)) :
    BitRealizer (⋃ n,S n) := by
  let r (n : ℕ) : BitRealizer (finiteInitial S n) :=
    Nat.rec (motive:=fun n=>BitRealizer (finiteInitial S n)) (R 0)
      (fun n r=>r.union (R (n+1))) n
  refine eventual r ?_ ?_
  · intro x hx
    obtain ⟨n,h⟩ := mem_iUnion.mp hx
    exact ⟨n,fun k hk=>finiteInitial_mono S hk (subset_finiteInitial S n h)⟩
  · intro x hx
    exact ⟨0,fun n _ h=>hx (finiteInitial_subset_union S n h)⟩

theorem allBorel {A : Set Cantor} (h : MeasurableSet A) : Nonempty (BitRealizer A) := by
  induction A,h using MeasurableSet.induction_on_open with
  | isOpen _ h => exact ⟨ofOpen h⟩
  | compl _ _ h => exact ⟨h.some.compl⟩
  | iUnion S _ _ h => exact ⟨ofCountableUnion S (fun n=>(h n).some)⟩

theorem every_borel_continuous_read_in_all_proper_extensions {A : Set Cantor} (mA : MeasurableSet A) :
    ∃ (I : BitIdeal ℕ) (f : Cantor→Cantor), I.Proper ∧ I.ContainsFinite ∧ I.Borel ∧
      Continuous f ∧ ∀ J : BitIdeal ℕ,J.Proper → I.sets ⊆ J.sets → A=f ⁻¹' J.codes := by
  let R := (allBorel mA).some
  let T : BitRealizer A := eventual (S:=fun _=>A) (fun _=>R)
    (fun _ h=>⟨0,fun _ _=>h⟩) (fun _ h=>⟨0,fun _ _=>h⟩)
  exact ⟨T.ideal,T.tape,T.proper,composeBlocks_containsFinite finiteIdeal_containsFinite,
    T.borel,T.continuous_tape,fun _ hj h=>T.exact_test hj h⟩

end BitRealizer
end InvariantsUniversality.PrimeExtension
