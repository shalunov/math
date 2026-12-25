import IUPrintedDiffuse743NativePrimeControls

/-! Category finite capture in the single-row application of Least-Supports.tex.
The parameters enumerate the discrete finite flips of each row. For a fixed
entry at x we compare with all enumerators at h x. Since we seek membership
in the list, the prefix of h need not be zero: one-row invariance allows us
to discard all finitely many rows touched by that prefix. -/

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.Chapter4.Interval (eventually_comeager_sections)

namespace InvariantsUniversality.PrimeExtension
noncomputable section

private abbrev RF := ℕ → ℕ

private def rowBank : ℕ → Finset ℕ :=
  Classical.choose (exists_surjective_nat (Finset ℕ))

private theorem rowBank_surj : Surjective rowBank :=
  Classical.choose_spec (exists_surjective_nat (Finset ℕ))

private def rowFlipMask (h : RF) : Cantor := fun i => decide (i ∈ rowBank (h (jpRow i)))

private def rowFlip (h : RF) (x : Cantor) : Cantor := bitShift (rowFlipMask h) x

private theorem rowFlip_cont : Continuous (fun p : Cantor × RF => rowFlip p.2 p.1) := by
  have c : Continuous rowFlipMask := by
    apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology (f := fun n : ℕ => decide (i ∈ rowBank n))).comp
      (continuous_apply (jpRow i))
  exact continuous_bitShift.comp ((c.comp continuous_snd).prodMk continuous_fst)

private def rowFlipShear : Cantor × RF ≃ₜ Cantor × RF where
  toEquiv := ⟨fun p => (rowFlip p.2 p.1,p.2), fun p => (rowFlip p.2 p.1,p.2),
    fun p => Prod.ext (bitShift_twice (rowFlipMask p.2) p.1) rfl,
    fun p => Prod.ext (bitShift_twice (rowFlipMask p.2) p.1) rfl⟩
  continuous_toFun := rowFlip_cont.prodMk continuous_snd
  continuous_invFun := rowFlip_cont.prodMk continuous_snd

private theorem rowFlip_finite (h : RF) (x : Cantor) (n : ℕ) :
    (rowTouches (bitsDiff x (rowFlip h x)) n).Finite := by
  apply ((rowBank (h n)).finite_toSet.image (fun i => (jpColumn i).2)).subset
  rintro m ⟨k,hk⟩
  refine ⟨tripleIndex n m k,?_,by simp⟩
  by_contra hm
  change tripleIndex n m k ∉ rowBank (h n) at hm
  change x (tripleIndex n m k) ≠ rowFlip h x (tripleIndex n m k) at hk
  simp [rowFlip, bitShift, rowFlipMask, hm] at hk

private def fillPrefix {n : ℕ} (s : Fin n → ℕ) : RF :=
  fun i => if hi : i < n then s ⟨i,hi⟩ else 0

private def spliceFlip {n : ℕ} (s : Fin n → ℕ) (x y : Cantor) : Cantor :=
  rawRowSplice (boolCode (Iio n)) (rowFlip (fillPrefix s) x) y

private theorem spliceFlip_residual {B : Set Cantor} (hB : B ∈ residual Cantor)
    {n : ℕ} (s : Fin n → ℕ) :
    ∀ᶠ p : CantorPair in residual _, spliceFlip s p.1 p.2 ∈ B := by
  let t := shiftHomeo (rowFlipMask (fillPrefix s))
  let T := t.prodCongr (Homeomorph.refl Cantor)
  have ht := tendsto_residual_of_isOpenMap T.continuous T.isOpenMap
  have hr := tendsto_residual_of_isOpenMap rawShear.continuous rawShear.isOpenMap
  let S := resampleShear (boolCode (Iio n))
  have hs := tendsto_residual_of_isOpenMap S.continuous S.isOpenMap
  have h := (tendsto_residual_of_isOpenMap
    (continuous_snd : Continuous (@Prod.snd Cantor Cantor)) isOpenMap_snd).eventually
      (show ∀ᶠ y in residual Cantor, y ∈ B from hB)
  refine (ht.eventually (hr.eventually (hs.eventually h))).mono ?_
  intro p hp
  change shiftResampling (boolCode (Iio n)) (bitShift p.2 (rowFlip (fillPrefix s) p.1)) p.2 ∈ B at hp
  rw [rawRowSplice_shear] at hp
  exact hp

private theorem spliceFlip_near {U : Set RF} (hU : IsOpen U) {h : RF} (hu : h ∈ U) :
    ∃ n, ∃ s : Fin n → ℕ, ∀ x y : Cantor, ∀ V : Set Cantor, IsOpen V →
      spliceFlip s x y ∈ V → ∃ h' ∈ U, rowFlip h' x ∈ V := by
  obtain ⟨I,W,hW,sub⟩ := isOpen_pi_iff.mp hU h hu
  obtain ⟨d,hd⟩ := Finset.bddAbove I
  let n := d+1
  let s := fun i : Fin n => h i.val
  refine ⟨n,s,?_⟩
  intro x y V hv hxy
  obtain ⟨m,_,hm⟩ := JPCube.exists_prefix hv hxy 0
  obtain ⟨c,hc⟩ := rowBank_surj ((Finset.range m).filter (fun i => x i ≠ y i))
  let h' := fun i => if i < n then h i else c
  refine ⟨h',sub ?_,hm (PiNat.mem_cylinder_iff.mpr ?_)⟩
  · intro i hi
    have lt : i < n := Nat.lt_succ_of_le (hd hi)
    simpa [h',lt] using (hW i hi).2
  intro i hi
  by_cases e : jpRow i < n
  · simp [spliceFlip,rawRowSplice,boolCode,rowFlip,rowFlipMask,bitShift,
      fillPrefix,s,h',e]
  · cases hx : x i <;> cases hy : y i <;>
      simp [spliceFlip,rawRowSplice,boolCode,rowFlip,rowFlipMask,bitShift,h',e,hc,hi,hx,hy]

private theorem category_entry_fibre {x : Cantor}
    (g : ℕ → Cantor → Cantor) (mg : ∀ n, Measurable (g n))
    (hrows : ∀ x y : Cantor, (∀ n, (rowTouches (bitsDiff x y) n).Finite) →
      Set.range (fun k => g k x) = Set.range (fun k => g k y))
    (i : ℕ) :
    ∃ k, ∃ U : Set RF, IsOpen U ∧ U.Nonempty ∧
      ∀ᶠ h in residual RF, h ∈ U → g k (rowFlip h x) = g i x := by
  have m : Measurable (fun h : RF => rowFlip h x) :=
    (rowFlip_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hb (k : ℕ) := (measurableSet_eq_fun ((mg k).comp m) (measurable_const
    (a := g i x))).residualEq_isOpen
  choose U o e using hb
  have hh : ∀ᶠ h in residual RF, ∀ k, g k (rowFlip h x) = g i x ↔ h ∈ U k :=
    eventually_countable_forall.mpr fun k => (e k).mem_iff
  obtain ⟨h,he⟩ := (dense_of_mem_residual hh).nonempty
  have hx : g i x ∈ range (fun k => g k (rowFlip h x)) := by
    rw [← hrows x (rowFlip h x) (rowFlip_finite h x)]
    exact ⟨i,rfl⟩
  obtain ⟨k,hk⟩ := hx
  exact ⟨k,U k,o k,⟨h,(he k).mp hk⟩,hh.mono fun _ hp => (hp k).mpr⟩

private theorem splice_list_eq (g : ℕ → Cantor → Cantor)
    (hsingle : ∀ n x y, Set.range (fun k => g k x) =
      Set.range (fun k => g k (rawRowSplice (boolCode {n}) y x)))
    (n : ℕ) (x y : Cantor) :
    range (fun k => g k y) = range (fun k => g k (rawRowSplice (boolCode (Iio n)) x y)) := by
  induction n with
  | zero =>
    have e : rawRowSplice (boolCode (Iio 0)) x y = y := by
      funext i
      simp [rawRowSplice, boolCode]
    rw [e]
  | succ n ih =>
    have e : rawRowSplice (boolCode {n}) x (rawRowSplice (boolCode (Iio n)) x y) =
        rawRowSplice (boolCode (Iio (n+1))) x y := by
      funext i
      by_cases hi : jpRow i = n
      · simp [rawRowSplice,boolCode,hi]
      · have lt : (jpRow i < n + 1) ↔ jpRow i < n := by omega
        simp [rawRowSplice,boolCode,hi,lt]
    rw [← e]
    exact ih.trans (hsingle n _ _)

/-- Category list erasure for Borel enumerations invariant under rowwise
finite changes and every single full-row replacement. The comparison is
of the ranges, not of enumerations with an imposed order. -/
theorem category_row_list_erasure
    (g : ℕ → Cantor → Cantor) (mg : ∀ n, Measurable (g n))
    (hrows : ∀ x y : Cantor, (∀ n, (rowTouches (bitsDiff x y) n).Finite) →
      Set.range (fun k => g k x) = Set.range (fun k => g k y))
    (hsingle : ∀ n x y, Set.range (fun k => g k x) =
      Set.range (fun k => g k (rawRowSplice (boolCode {n}) y x))) :
    ∃ z : Cantor, ∀ᶠ x in residual Cantor,
      Set.range (fun k => g k x) = Set.range (fun k => g k z) := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  choose D hD hCont using fun k => measurable_baire_continuity (mg k)
  let B := {x : Cantor | ∀ k, x ∈ D k}
  have b : B ∈ residual Cantor := eventually_countable_forall.mpr fun k => hD k
  have bx : ∀ᶠ p : Cantor × RF in residual _, rowFlip p.2 p.1 ∈ B := by
    have h := (tendsto_residual_of_isOpenMap (continuous_fst : Continuous (@Prod.fst Cantor RF))
      isOpenMap_fst).eventually (show ∀ᶠ y in residual Cantor, y ∈ B from b)
    exact (tendsto_residual_of_isOpenMap rowFlipShear.continuous rowFlipShear.isOpenMap).eventually h
  have sec : ∀ᶠ x in residual Cantor, ∀ᶠ h in residual RF, rowFlip h x ∈ B :=
    eventually_comeager_sections bx
  have xgood : ∀ᶠ p : CantorPair in residual _, ∀ᶠ h in residual RF, rowFlip h p.1 ∈ B :=
    (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually sec
  have ygood : ∀ᶠ p : CantorPair in residual _, ∀ n, ∀ s : Fin n → ℕ, spliceFlip s p.1 p.2 ∈ B :=
    eventually_countable_forall.mpr fun n =>
      eventually_countable_forall.mpr fun s => spliceFlip_residual b s
  have inc : ∀ᶠ p : CantorPair in residual _,
      range (fun i => g i p.1) ⊆ range (fun i => g i p.2) := by
    refine (xgood.and ygood).mono ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩ _ ⟨i,rfl⟩
    obtain ⟨k,U,o,⟨h,hu⟩,eq⟩ := category_entry_fibre (x:=x) g mg hrows i
    obtain ⟨n,s,reach⟩ := spliceFlip_near o hu
    change ∀ᶠ h in residual RF, rowFlip h x ∈ B at hx
    let z := spliceFlip s x y
    have hz : z ∈ B := hy n s
    change g i x ∈ range (fun i => g i y)
    rw [splice_list_eq g hsingle n (rowFlip (fillPrefix s) x) y]
    refine ⟨k,?_⟩
    change g k z = g i x
    by_contra hn
    obtain ⟨V,oV,eV⟩ := continuousOn_iff'.mp (hCont k) ({g i x}ᶜ) isClosed_singleton.isOpen_compl
    have hv : z ∈ V := (show z ∈ V ∩ D k by rw [←eV]; exact ⟨hn,hz k⟩).1
    obtain ⟨q,uq,vq⟩ := reach x y V oV hv
    have cm : Continuous (fun q : RF => rowFlip q x) :=
      rowFlip_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨q,⟨uq,vq⟩,bq,eq'⟩ := (dense_of_mem_residual (hx.and eq)).inter_open_nonempty _
      (o.inter (oV.preimage cm)) ⟨q,uq,vq⟩
    have bad : rowFlip q x ∈ (g k ⁻¹' {g i x}ᶜ) ∩ D k := by
      rw [eV]
      exact ⟨vq,bq k⟩
    exact bad.1 (eq' uq)
  have rev := (tendsto_residual_of_isOpenMap (Homeomorph.prodComm Cantor Cantor).continuous
    (Homeomorph.prodComm Cantor Cantor).isOpenMap).eventually inc
  have same : ∀ᶠ p : CantorPair in residual _,
      range (fun i => g i p.2) = range (fun i => g i p.1) :=
    (inc.and rev).mono fun _ h => Subset.antisymm h.2 h.1
  obtain ⟨z,hz⟩ := (dense_of_mem_residual (eventually_comeager_sections same)).nonempty
  exact ⟨z,hz⟩

end

#print axioms category_row_list_erasure

end InvariantsUniversality.PrimeExtension
