import IU1083Matrices

/-! The entire original arithmetic obligation, independent of countability,
Cohen or random generics and any optional assumption of full ZFC. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing ZFSet

theorem arithmetic : ∀ᶠ M in finiteZFC, Arithmetic M := by
  filter_upwards [models,Text.words_mem,Text.order_mem,square_mem,test_mem,Text.interleave,
    Text.calc_mem,Offsets.size_arithmetic,flatten_mem,PairNames.pairs_mem,graph_id,
    Streams.step,Streams.tag_graph,Streams.restrict,Streams.pools,Streams.matrix,Offsets.first,
    Numbers.coding,OrdinalTests.sepDecision,OrdinalTests.sepEntry]
    with M md w o sq d i c sz f p idg st tg r pl mx fst cd sd se
  exact ⟨md,w,o,sq w o,d w o,i,c,sz,f,p,idg,st,tg,r,pl,mx,fst,cd,sd,se⟩

theorem finite_arithmetic :
    ∃ L : List Instance, Sentences.Closed (Sentences.theory L) ∧
      ∀ M : Z, M.IsTransitive → Sentences.Satisfies M (Sentences.theory L) → Arithmetic M :=
  Sentences.finite_sentences arithmetic

theorem same_structure : ∀ᶠ (M : Z) in finiteZFC, ∀ B : Base M, ∀ c, Cohen M c →
    SameStructure M (B.ext c) := by
  filter_upwards [arithmetic] with M a B c h
  exact Size.preserve B a.ordinal h

theorem finite_cohen : ∃ L : List Instance, Sentences.Closed (Sentences.theory L) ∧
    ∀ M : Z, M.IsTransitive → Sentences.Satisfies M (Sentences.theory L) →
    Countable (↥M) → ∃ B : Base M, ∀ c, Cohen M c → SameStructure M (B.ext c) := by
  apply Sentences.finite_sentences
  filter_upwards [Text.base,same_structure] with M b k h
  exact ⟨b h,k _⟩

end IU1083.FO
