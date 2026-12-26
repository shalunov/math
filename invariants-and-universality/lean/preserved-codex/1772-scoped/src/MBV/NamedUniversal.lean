import MBV.CrossEdges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name

section
variable {A I : Type u} [Preorder A] {lab : I → PSet.{u}}
local notation "B" => PosetRO A
local notation "N" => Name B

/-- Formula for an actual graph on the checked vertex roster at a
Boolean context. -/
structure GraphAt (lab : I → PSet.{u}) (c : B) (X : N) : Prop where
  dom : c ≤ sub X (check (groundPairs lab))
  symm : ∀ x y, c ⊓ mem (pair (check (lab x)) (check (lab y))) X =
      c ⊓ mem (pair (check (lab y)) (check (lab x))) X
  loopless : ∀ x, c ⊓ mem (pair (check (lab x)) (check (lab x))) X = ⊥

/-- A single relation name is total, functional and injective, and
preserves and reflects edges at every name for an image. -/
structure EmbeddingAt (lab : I → PSet.{u}) (c : B) (X H E : N) : Prop where
  dom : c ≤ sub E (check (groundPairs lab))
  total : ∀ x, c ≤ ⨆ z : N, mem z (check (ProofRoster I lab)) ⊓ assignedPairRead lab E x z
  fibre : ∀ x z w, (c ⊓ assignedPairRead lab E x z) ⊓ assignedPairRead lab E x w ≤ beq z w
  injective : ∀ x y, x ≠ y → ∀ z w,
    (c ⊓ assignedPairRead lab E x z) ⊓ assignedPairRead lab E y w ≤ (beq z w)ᶜ
  signs : ∀ x y z w,
    let d := (c ⊓ assignedPairRead lab E x z) ⊓ assignedPairRead lab E y w
    d ⊓ mem (pair (check (lab x)) (check (lab y))) X = d ⊓ mem (pair z w) H

/-- The universal graph and embeddings are names in the very same
regular open algebra. Guests may be defined only at the local context. -/
def UniversalName (lab : I → PSet.{u}) (H : N) : Prop :=
  GraphAt lab ⊤ H ∧ ∀ (c : B) (X : N), GraphAt lab c X → ∃ E : N, EmbeddingAt lab c X H E

theorem graph_actual (hl : ∀ i j, PSet.Equiv (lab i) (lab j) → i = j)
    (H : BooleanSimpleGraph B I) : GraphAt lab ⊤ (H.readGraph lab) := by
  classical
  constructor
  · change (⊤ : B) ≤ ⨅ ij : I × I, H.bit ij.1 ij.2 ⇨
      mem (pair (check (lab ij.1)) (check (lab ij.2))) (check (groundPairs lab))
    apply le_iInf
    intro ij
    have hj : groundPair (lab ij.1) (lab ij.2) ∈ groundPairs lab := PSet.Mem.mk
      (fun xy : I × I => groundPair (lab xy.1) (lab xy.2)) ij
    rw [← check_groundPair,check_mem_exact,ite_eq_left hj]
    exact le_himp_iff.2 le_top
  · intro x y
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read _ hl,ground_graphMatrix_read _ hl,H.symm x y]
  · intro x
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read _ hl,H.loopless,inf_bot_eq]

theorem family_actual (f : I → N) (hf : ∀ p : A, ∀ x,
    condition p ≤ mem (f x) (check (ProofRoster I lab))) :
    (⊤ : B) ≤ sub (namedFamilyGraph lab f) (check (groundPairs lab)) := by
  change (⊤ : B) ≤ ⨅ x : I, (⊤ : B) ⇨
    mem (pair (check (lab x)) (f x)) (check (groundPairs lab))
  apply le_iInf
  intro x
  rw [top_himp]
  have hx : (⊤ : B) ≤ mem (f x) (check (ProofRoster I lab)) :=
    fun p _ => (condition_le_iff _ _).1 (hf p x)
  change (⊤ : B) ≤ ⨆ z : I, (⊤ : B) ⊓ beq (f x) (check (lab z)) at hx
  refine hx.trans (iSup_le fun z => ?_)
  change _ ≤ ⨆ xy : I × I, (⊤ : B) ⊓
    beq (pair (check (lab x)) (f x)) (check (groundPair (lab xy.1) (lab xy.2)))
  apply le_iSup_of_le (x,z)
  rw [check_groundPair]
  exact inf_le_inf le_rfl (pair_congr (by rw [beq_refl]; exact le_top) le_rfl)

theorem family_embedding (hl : ∀ i j, PSet.Equiv (lab i) (lab j) → i = j)
    (H : BooleanSimpleGraph B I)
    (h : ∀ G : BooleanSimpleGraph B I, ∃ f : I → N,
      ∀ p : A, LocalNamedEmbedding lab p G H f) : UniversalName lab (H.readGraph lab) := by
  refine ⟨graph_actual hl H,?_⟩
  intro c X hX
  obtain ⟨G,_,hg⟩ := normalizeActualGraph_in_context lab X c hX.dom hX.symm hX.loopless
  obtain ⟨f,hf⟩ := h G
  let E := namedFamilyGraph lab f
  have he (p : A) : LocalActualEmbeddingTruth lab (condition p) G H E :=
    assignment_to_localActualEmbedding lab hl p G H f (hf p)
  refine ⟨E,le_top.trans (family_actual f (fun p => (hf p).1)),?_,?_,?_,?_⟩
  · exact fun x p _ => (condition_le_iff _ _).1 ((he p).total x)
  · intro x z w p hp
    have hy := (condition_le_iff _ _).2 hp
    exact (condition_le_iff _ _).1
      ((le_inf (le_inf le_rfl (hy.trans (inf_le_left.trans inf_le_right)))
        (hy.trans inf_le_right)).trans ((he p).fibre x z w))
  · intro x y hn z w p hp
    have hy := (condition_le_iff _ _).2 hp
    exact (condition_le_iff _ _).1
      ((le_inf (le_inf le_rfl (hy.trans (inf_le_left.trans inf_le_right)))
        (hy.trans inf_le_right)).trans ((he p).injective x y hn z w))
  · intro x y z w
    let d := (c ⊓ assignedPairRead lab E x z) ⊓ assignedPairRead lab E y w
    have aux : d ⊓ G.bit x y = d ⊓ mem (pair z w) (H.readGraph lab) := by
      apply graph_dense_equal
      intro p
      have hd : condition p ⊓ d =
          ((condition p ⊓ assignedPairRead lab E x z) ⊓ assignedPairRead lab E y w) ⊓ c := by
        unfold d
        ac_rfl
      refine ⟨p,le_rfl,?_⟩
      rw [← inf_assoc _ d (G.bit x y),← inf_assoc _ d (mem (pair z w) (H.readGraph lab)),hd,
        inf_right_comm _ c (G.bit x y),inf_right_comm _ c (mem (pair z w) (H.readGraph lab))]
      exact congrArg (· ⊓ c) ((he p).signs x y z w)
    rw [hg,← inf_assoc,inf_eq_left.2 (show d ≤ c from inf_le_left.trans inf_le_left)] at aux
    exact aux

#print axioms graph_actual
#print axioms family_actual
#print axioms family_embedding
end

end MixedBV
end
