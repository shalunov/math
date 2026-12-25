module
public import IU156CyclicTable

/-! Theorem 15.6.1, lines 914–921. Use the same receiving table throughout
the cyclic exhaustion. Multiplication of the sequences is coordinatewise,
and equality means eventual equality in both coordinates. -/
@[expose] public section
open scoped Cardinal DirectSum Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Integral
open SemigroupTests (Label square_labels)
noncomputable section

variable {D B : Type u} [AddCommGroup D] [AddCommGroup B]
variable {c : Cardinal.{u}} {E : Set (RingWord × RingWord)}

/-- The tagged labels read an arbitrary ordered table, including both
orientations. The extra order index is used by table_match. -/
theorem tagged_table (hD : Cardinal.mk D ≤ c)
    (hU : ∃ H : IU.Root.Packing.Array 2 c (Slot c),
      ∀ A : IU.Root.Packing.Array 2 c (Slot c), ArrayReceives A H) :
    ∃ r : Label c → Label c → D, ∀ (I : Type u), Cardinal.mk I ≤ c →
      ∀ w : I → I → D, ∃ e : I ↪ Label c, ∀ i j, r (e i) (e j) = w i j := by
  obtain ⟨U,h⟩ := square_labels hU
  let a := toOrdinalSlots hD
  let d := Function.invFun a
  have hd (x : D) : d (a x) = x := Function.leftInverse_invFun a.injective x
  refine ⟨fun i j => d (U i.2.1 j.2.2),?_⟩
  intro I hI w
  rcases isEmpty_or_nonempty I with h0|h1
  · exact ⟨Function.Embedding.ofIsEmpty, fun i => isEmptyElim i⟩
  let t := toOrdinalSlots hI
  let v := Function.invFun t
  have hv (x : I) : v (t x) = x := Function.leftInverse_invFun t.injective x
  obtain ⟨row,col,hu⟩ := h (fun i j => a (w (v i) (v j)))
  let g : I ↪ Label c := ⟨fun x => (t x,row (t x),col (t x)),
    fun _ _ he => t.injective (congrArg Prod.fst he)⟩
  refine ⟨g,fun i j => ?_⟩
  change d (U (row (t i)) (col (t j))) = w i j
  rw [hu,hv,hv,hd]

def commonTable (c : Cardinal.{u}) (E : Set (RingWord × RingWord))
    (T : Axis c →+ Axis c →+ D) : Prop :=
  formTests E T ∧ ∀ (B : Type u) [AddCommGroup B], CyclicDecompAt B c →
    ∀ t : B →+ B →+ D, formTests E t →
    ∃ e : B →+ Axis c, Function.Injective e ∧ ∀ x y, T (e x) (e y) = t x y

theorem common_table (E : Set (RingWord × RingWord)) (hD : Cardinal.mk D ≤ c)
    (hU : ∃ H : IU.Root.Packing.Array 2 c (Slot c),
      ∀ A : IU.Root.Packing.Array 2 c (Slot c), ArrayReceives A H) :
    ∃ T : Axis c →+ Axis c →+ D, commonTable c E T := by
  obtain ⟨raw,hw⟩ := tagged_table hD hU
  let r (i j : Code c) := raw i.1 j.1
  refine ⟨table E Prod.snd r,⟨table_pair E Prod.snd r,table_diag E Prod.snd r⟩,?_⟩
  rintro B _ ⟨I,n,hI,⟨f⟩⟩ t ht
  let u := formPullback f.toAddMonoidHom f.toAddMonoidHom t
  have hu : formTests E u :=
    ⟨fun p hp x y => ht.1 p hp (f x) (f y), fun p hp x => ht.2 p hp (f x)⟩
  obtain ⟨g,hg⟩ := hw I hI (fun i j => u (gen n i) (gen n j))
  let e : I ↪ Code c := ⟨fun i => (g i,n i),fun _ _ h => g.injective (congrArg Prod.fst h)⟩
  obtain ⟨l,hl,hl'⟩ := table_match E r n u hu e (fun _ => rfl) hg
  refine ⟨l.comp f.symm.toAddMonoidHom,hl.comp f.symm.injective,fun x y => ?_⟩
  have h := hl' (f.symm x) (f.symm y)
  change table E Prod.snd r _ _ = t (f (f.symm x)) (f (f.symm y)) at h
  rw [f.apply_symm_apply,f.apply_symm_apply] at h
  exact h

abbrev seqTable (T : Axis c →+ Axis c →+ D) := sequenceForm (fun _ => T)

theorem seq_tests {T : Axis c →+ Axis c →+ D} (hT : formTests E T) :
    formTests E (seqTable T) := by
  constructor
  · intro p hp x y
    obtain ⟨x,rfl⟩ := sequenceMk_surjective x
    obtain ⟨y,rfl⟩ := sequenceMk_surjective y
    rw [seqTable,sequenceForm_of,sequenceForm_of,← map_zsmul,← map_zsmul,← map_add]
    exact (congrArg sequenceMk (show _ = (0 : ℕ → D) from funext fun n => hT.1 p hp (x n) (y n))).trans (map_zero _)
  · intro p hp x
    obtain ⟨x,rfl⟩ := sequenceMk_surjective x
    rw [seqTable,sequenceForm_of,← map_zsmul]
    exact (congrArg sequenceMk (show _ = (0 : ℕ → D) from funext fun n => hT.2 p hp (x n))).trans (map_zero _)

theorem seq_receives (hc : ℵ₀ ≤ c) {T : Axis c →+ Axis c →+ D}
    (hT : commonTable c E T) (hB : Cardinal.mk B ≤ c)
    (t : B →+ B →+ D) (ht : formTests E t) :
    ∃ l : B →+ SequenceQuotient (Axis c), Function.Injective l ∧
      ∀ x y, seqTable T (l x) (l y) = sequenceDiagonal D (t x y) := by
  obtain ⟨S,⟨Q⟩⟩ := abelian_has_cyclic_stages hc hB
  have hstage (n : ℕ) : ∃ e : S.level n →+ Axis c, Function.Injective e ∧
      ∀ x y : S.level n, T (e x) (e y) = t x.val y.val := by
    apply hT.2 (S.level n) ⟨Q.I n,Q.ord n,Q.small n,⟨Q.iso n⟩⟩
      (formPullback (S.level n).subtype (S.level n).subtype t)
    exact ⟨fun p hp x y => ht.1 p hp x.val y.val,fun p hp x => ht.2 p hp x.val⟩
  choose e he h using hstage
  refine ⟨S.seqEmbedding e,S.seqEmbedding_injective e he,fun x y => ?_⟩
  change sequenceForm (fun _ => T) (sequenceMk (S.threadValue e x))
    (sequenceMk (S.threadValue e y)) = sequenceMk (fun _ => t x y)
  rw [sequenceForm_of,sequenceMk_eq_iff]
  obtain ⟨n,hx⟩ := S.covers x
  obtain ⟨m,hy⟩ := S.covers y
  refine ⟨max n m,fun k hk => ?_⟩
  have h₁ := S.mono ((le_max_left n m).trans hk) hx
  have h₂ := S.mono ((le_max_right n m).trans hk) hy
  rw [S.threadValue_in e x k h₁,S.threadValue_in e y k h₂]
  exact h k ⟨x,h₁⟩ ⟨y,h₂⟩

#print axioms common_table
#print axioms seq_tests
#print axioms seq_receives
end
end IU.Root.Ch17.JointGroups.Boundary.Integral
