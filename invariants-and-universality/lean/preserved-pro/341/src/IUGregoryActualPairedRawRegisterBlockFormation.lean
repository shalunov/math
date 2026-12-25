import IUGregoryActualPairedRawRegisterBlock
import IUGregoryActualRawFiniteSyntaxObjects

namespace InvariantsUniversality.GregoryFragment.OmegaStandard

/-- Build the actual finite roster and the actual graph of the requested
registers, then pair those two real objects in their original raw ambient.
The graph is exact on the indexed rows and has no other row; the value
roster contains exactly the chosen entries, even if some values repeat. -/
theorem actual_finite_raw_register_packet
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (pair : ∀ a b, ∃ q, ModelsSetPair (rawMem E) q a b)
    (ins : HasInternalInsert (rawMem E)) (startAddr : ℕ)
    {count : ℕ} (r : Fin count→ℕ) :
    ∃ graph values cert, ModelsSetPair (rawMem E) cert graph values ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin count => nums (startAddr+i.val)) r graph ∧
      ∀ x, rawMem E x values ↔ ∃ i, x=r i := by
  let R := rawMem E
  have empty (x : ℕ) : ¬R x (nums 0) :=
    fun h => Bool.false_ne_true ((H.1 x).symm.trans h)
  obtain ⟨graph,hG⟩ := actual_finite_index_graph R (nums 0) empty ins pair
    (fun i : Fin count => nums (startAddr+i.val)) r
  obtain ⟨values,hV⟩ := actual_finite_member_set R (nums 0) empty ins r
  obtain ⟨cert,hC⟩ := pair graph values
  exact ⟨graph,values,cert,hC,hG,hV⟩

/-- Append just the actual paired register certificate to the old
assignment. If the chosen values satisfy the real bounded inference
matrix, the same physical verifier accepts that appended certificate. -/
theorem actual_paired_register_block_bounded_exists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b, (∀ x, rawMem E x a ↔ rawMem E x b) → a=b)
    (pair : ∀ a b, ∃ q, ModelsSetPair (rawMem E) q a b)
    (ins : HasInternalInsert (rawMem E))
    {n p count : ℕ} (startAddr : ℕ) (om : Fin n) (old : Fin p→Fin n)
    (matrix : DeltaFormula (p+count)) (t : Fin n→ℕ) (hOm : t om=omega)
    (r : Fin count→ℕ)
    (run : matrix.realize (rawMem E) (Fin.append (t ∘ old) r)) :
    ∃ graph values cert, ModelsSetPair (rawMem E) cert graph values ∧
      ModelsIndexGraph (rawMem E) (fun i : Fin count => nums (startAddr+i.val)) r graph ∧
      (∀ x, rawMem E x values ↔ ∃ i, x=r i) ∧
      (DeltaFormula.bindPairedRawRegisterBlockF startAddr count om.castSucc (Fin.last n)
        (fun i => (old i).castSucc) matrix).realize (rawMem E) (Fin.snoc t cert) := by
  obtain ⟨graph,values,cert,hPair,hGraph,hValues⟩ :=
    H.actual_finite_raw_register_packet pair ins startAddr r
  let t' : Fin (n+1)→ℕ := Fin.snoc t cert
  let old' : Fin p→Fin (n+1) := fun i => (old i).castSucc
  have hOm' : t' om.castSucc=omega := by
    simpa only [t',Fin.snoc_castSucc] using hOm
  have same : t' ∘ old' = t ∘ old := by
    funext i
    simp only [Function.comp_apply,t',old',Fin.snoc_castSucc]
  refine ⟨graph,values,cert,hPair,hGraph,hValues,
    (DeltaFormula.realize_bindPairedRawRegisterBlockF H ext startAddr count
      om.castSucc (Fin.last n) old' matrix t' hOm').mpr ⟨graph,values,r,?_ ,?_ ,?_⟩⟩
  · simpa only [t',Fin.snoc_last] using hPair
  · intro i
    exact ⟨(hValues _).mpr ⟨i,rfl⟩,hGraph.1 i⟩
  · rwa [same]

end InvariantsUniversality.GregoryFragment.OmegaStandard

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_finite_raw_register_packet
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_paired_register_block_bounded_exists
