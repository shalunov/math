import IUCompactFibreBranchGeometry
import IUCompactFibreHurewiczTest

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

theorem bairePrefixCell_digits {u : List ℕ} {v w : BaireTape}
    (hv : v∈bairePrefixCell u) (hw : w∈bairePrefixCell u) {i : ℕ} (hi : i<u.length) :
    v i=w i := by
  have eq : naturalPath w u.length=u := hw
  have h : v∈PiNat.cylinder w u.length := by rwa [← bairePrefixCell_at_path,eq]
  exact PiNat.mem_cylinder_iff.mp h i hi

theorem tendsto_from_eventual_digits {D : Type*} [TopologicalSpace D]
    {q : ℕ→ℕ→D} {y : ℕ→D} (h : ∀ i,∀ᶠ n in atTop,q n i=y i) :
    Tendsto q atTop (𝓝 y) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact Tendsto.congr' ((h i).mono (fun _ e=>e.symm)) tendsto_const_nhds

namespace FullFibreHeap

variable {f g : BaireTape→Cantor×Cantor} {V : ℕ→Set BaireTape}

theorem branch_pos_subset (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) :
    (H.branch b (n+1)).pos f⊆(H.branch b n).pos f := by
  apply inter_subset_inter _ (preimage_mono (H.branch_output_subset b n))
  unfold branch
  rw [fibreHeapAddress]
  split
  · exact (H.splitting _).2.2.2.2.1
  · exact (H.splitting _).2.2.2.1

theorem branch_pos_width (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) (h : b n=true) :
    n+1≤(H.branch b (n+1)).positive.length := by
  apply (Nat.succ_le_succ (fibreHeapAddress_depth b n)).trans
  unfold branch
  rw [fibreHeapAddress,ite_eq_left h]
  exact (H.splitting _).2.2.2.2.2.2.2.2.1

theorem branch_neg_subset (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) (h : b n=false) :
    (H.branch b (n+1)).neg g⊆(H.branch b n).neg g := by
  apply inter_subset_inter _ (preimage_mono (H.branch_output_subset b n))
  unfold branch
  have hn : b n≠true := by rw [h];decide
  rw [fibreHeapAddress,ite_eq_right hn]
  exact (H.splitting _).2.2.2.2.2.1

theorem branch_neg_width (H : FullFibreHeap f g V) (b : Cantor) (n : ℕ) (h : b n=false) :
    n+1≤(H.branch b (n+1)).negative.length := by
  apply (Nat.succ_le_succ (fibreHeapAddress_depth b n)).trans
  unfold branch
  have hn : b n≠true := by rw [h];decide
  rw [fibreHeapAddress,ite_eq_right hn]
  exact (H.splitting _).2.2.2.2.2.2.2.2.2

/-- Approximations in the base and nested witness prefixes yield real
Baire input limits. No compactness of the Baire witness space is used. -/
theorem range_of_nested_branch_witnesses (H : FullFibreHeap f g V) (b : Cantor)
    {h : BaireTape→Cantor×Cantor} (ch : Continuous h) (x : Cantor) (N : ℕ)
    (W : ℕ→Set BaireTape) (pref : ℕ→List ℕ)
    (nest : Antitone W)
    (prefixSub : ∀ n,W n⊆bairePrefixCell (pref n))
    (width : ∀ i,∃ n,i<(pref n).length)
    (out : ∀ n,W n⊆(Prod.snd∘h) ⁻¹' cubeCell (H.branch b (N+n)).output)
    (hit : ∀ n,x∈closure ((Prod.fst∘h) '' W n)) :
    (x,H.read b)∈range h := by
  have find (n : ℕ) : ∃ t∈W n,(h t).1∈PiNat.cylinder x n := by
    obtain ⟨u,hu,⟨z,hz,eq⟩⟩ := mem_closure_iff.mp (hit n) (PiNat.cylinder x n)
      (PiNat.isOpen_cylinder (fun _ : ℕ=>Bool) x n) (PiNat.mem_cylinder_iff_eq.mpr rfl)
    refine ⟨z,hz,?_⟩
    change (h z).1=u at eq
    rwa [eq]
  choose z hz hx using find
  choose n hn using width
  let t : BaireTape := fun i=>z (n i) i
  have ht : Tendsto z atTop (𝓝 t) := tendsto_from_eventual_digits (fun i=>by
    filter_upwards [eventually_ge_atTop (n i)] with m hm
    exact bairePrefixCell_digits (prefixSub _ (nest hm (hz m))) (prefixSub _ (hz (n i))) (hn i))
  have hfst : Tendsto (Prod.fst∘h∘z) atTop (𝓝 x) := tendsto_from_eventual_digits (fun i=>by
    filter_upwards [eventually_ge_atTop (i+1)] with m hm
    exact PiNat.mem_cylinder_iff.mp (hx m) i (by omega))
  have hsnd : Tendsto (Prod.snd∘h∘z) atTop (𝓝 (H.read b)) :=
    tendsto_from_eventual_digits (fun i=>by
      filter_upwards [eventually_ge_atTop (i+1)] with m hm
      exact PiNat.mem_cylinder_iff.mp (H.read_prefix b (N+m) (out m (hz m))) i (by omega))
  exact ⟨t,tendsto_nhds_unique (ch.continuousAt.tendsto.comp ht) (hfst.prodMk_nhds hsnd)⟩

theorem positive_branch_read (H : FullFibreHeap f g V) (cf : Continuous f) (x : Cantor)
    (xpos : ∀ i,x∈closure ((Prod.fst∘f) '' (H.nodes i).pos f))
    (b : Cantor) (hb : b∉eventuallyZero) : (x,H.read b)∈range f := by
  apply H.range_of_nested_branch_witnesses b cf x 0
    (fun n=>(H.branch b n).pos f) (fun n=>(H.branch b n).positive)
  · exact antitone_nat_of_succ_le (H.branch_pos_subset b)
  · exact fun _=>inter_subset_left
  · intro i
    have existsOne : ∃ n,i≤n ∧ b n=true := by
      by_contra! h
      apply hb
      exact mem_iUnion.mpr ⟨i,fun n hn=>Bool.eq_false_of_not_eq_true (h n hn)⟩
    obtain ⟨n,hn,he⟩ := existsOne
    exact ⟨n+1,lt_of_lt_of_le (by omega) (H.branch_pos_width b n he)⟩
  · intro n
    rw [zero_add]
    exact inter_subset_right
  · exact fun n=>xpos (fibreHeapAddress b n)

theorem negative_branch_read (H : FullFibreHeap f g V) (cg : Continuous g) (x : Cantor)
    (xneg : ∀ i,x∈closure ((Prod.fst∘g) '' (H.nodes i).neg g))
    (b : Cantor) (hb : b∈eventuallyZero) : (x,H.read b)∈range g := by
  obtain ⟨N,hN⟩ := mem_iUnion.mp hb
  apply H.range_of_nested_branch_witnesses b cg x N
    (fun n=>(H.branch b (N+n)).neg g) (fun n=>(H.branch b (N+n)).negative)
  · apply antitone_nat_of_succ_le
    intro n
    rw [Nat.add_succ]
    exact H.branch_neg_subset b (N+n) (hN _ (by omega))
  · exact fun _=>inter_subset_left
  · intro i
    refine ⟨i+1,?_⟩
    rw [Nat.add_succ]
    exact lt_of_lt_of_le (by omega) (H.branch_neg_width b (N+i) (hN _ (by omega)))
  · exact fun _=>inter_subset_right
  · exact fun n=>xneg (fibreHeapAddress b (N+n))

end FullFibreHeap

/-- Saint-Raymond Lemmas 7–8: global survival gives one actual
continuous Cantor test, simultaneously in one particular fibre. -/
theorem same_fibre_cantor_test_of_nonextinction {f g : BaireTape→Cantor×Cantor}
    (cf : Continuous f) (cg : Continuous g) (dis : Disjoint (range f) (range g))
    {V : ℕ→Set BaireTape} (basis : IsTopologicalBasis (range V))
    (live : ∀ a : CountableRank,(fibreDerivativeStage f (range g) V a.val).Nonempty) :
    ∃ (x : Cantor) (h : Cantor→Cantor),Continuous h ∧
      (∀ b∉eventuallyZero,(x,h b)∈range f) ∧
      (∀ b∈eventuallyZero,(x,h b)∈range g) := by
  obtain ⟨T⟩ := full_fibre_heap_of_nonextinction cf dis basis live
  obtain ⟨x,hx⟩ := T.common_parameter
  exact ⟨x,T.read,T.read_continuous,T.positive_branch_read cf x (fun i=>(hx i).1),
    T.negative_branch_read cg x (fun i=>(hx i).2)⟩

end InvariantsUniversality.CountableNovikov
