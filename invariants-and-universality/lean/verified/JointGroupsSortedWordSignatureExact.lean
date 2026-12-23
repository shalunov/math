module
public import JointGroupsCyclicWordStageExact
public import JointGroupsSortedSetNormalizeExact
public import JointGroupsFixedColorPaintExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev WordOpIndex (P : SortedOperationSignature.{u}) :=
  (P.Sym × ℕ × ℕ × ℕ × Fin 3) ⊕ (P.sorts × ℕ × ℕ × Fin 3)

instance wordOpIndex_Countable {P : SortedOperationSignature.{u}} [Countable P.sorts] [Countable P.Sym] :
    Countable (WordOpIndex P) := by unfold WordOpIndex; infer_instance

instance cyclicLexeme_Countable : Countable (CyclicLexeme.{u}) :=
  Countable.of_equiv (Option (ℕ ⊕ ℤ)) Equiv.ulift.symm

abbrev wordOpArity (P : SortedOperationSignature.{u}) : WordOpIndex P → ℕ
  | .inl g => P.arity g.1
  | .inr _ => 1

def wordOpInput (P : SortedOperationSignature.{u}) :
    (z : WordOpIndex P) → Fin (wordOpArity P z) → P.sorts
  | .inl g,i => P.input g.1 i
  | .inr g,_ => g.1

abbrev wordExpansionSig (P : SortedOperationSignature.{u}) : SortedOperationSignature.{u} :=
  ⟨P.sorts,WordOpIndex P,wordOpArity P,
    fun z => by cases z with | inl g => exact P.positive g.1 | inr _ => exact Nat.one_pos,
    wordOpInput P,fun z => z.elim (fun g => P.output g.1) Prod.fst⟩

abbrev multiplyWordOp {P : SortedOperationSignature.{u}} (f : P.Sym) (n m j : ℕ) (k : Fin 3) : WordOpIndex P :=
  .inl (f,n,m,j,k)

abbrev pointWordOp {P : SortedOperationSignature.{u}} (s : P.sorts) (m j : ℕ) (k : Fin 3) : WordOpIndex P :=
  .inr (s,m,j,k)

section Translate
variable {P : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedAddCode P a)
local instance wordGuestAddGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {S : ∀ s, AdditiveStages (A.carrier s).verts}
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)

abbrev SortedWordLetter (s : P.sorts) := StageCyclicLetter (Q s) ⊕ (A.carrier s).verts

def sortGenWord (f : P.Sym) (n : ℕ) (j : ∀ i, (Q (P.input f i)).I n) :
    ∀ i, SortedWordLetter A Q (P.input f i) := fun i => .inl (.inl ⟨n,j i⟩)

theorem sortGenWord_injective (f : P.Sym) (n : ℕ) : Function.Injective (sortGenWord A Q f n) := by
  intro x y h
  funext i
  exact eq_of_heq ((Sigma.mk.inj_iff.mp (Sum.inl_injective
    (Sum.inl_injective (congrFun h i)))).2)

def wordGuestOperation :
    ∀ f : (wordExpansionSig P).Sym, (∀ i, SortedWordLetter A Q ((wordExpansionSig P).input f i)) →
      SortedWordLetter A Q ((wordExpansionSig P).output f)
  | .inl (f,n,m,j,k),x =>
      if h : ∃ v, sortGenWord A Q f n v = x then
        .inl (codedStageWord (Q (P.output f)) (A.operate f
          (fun i => ((Q (P.input f i)).gen n (h.choose i)).val)) m j k)
      else .inl (.inr cyclicEnd)
  | .inr (s,m,j,k),x =>
      match x (show Fin 1 from 0) with
      | .inr y => .inl (codedStageWord (Q s) y m j k)
      | .inl _ => .inl (.inr cyclicEnd)

theorem wordGuestOperation_mult (f : P.Sym) (n m j : ℕ) (k : Fin 3) (v : ∀ i, (Q (P.input f i)).I n) :
    wordGuestOperation A Q (multiplyWordOp f n m j k) (sortGenWord A Q f n v) =
      .inl (codedStageWord (Q (P.output f)) (A.operate f
        (fun i => ((Q (P.input f i)).gen n (v i)).val)) m j k) := by
  have h : ∃ w, sortGenWord A Q f n w = sortGenWord A Q f n v := ⟨v,rfl⟩
  unfold multiplyWordOp
  simp only [wordGuestOperation,dite_eq_left h,sortGenWord_injective A Q f n h.choose_spec]

theorem wordGuestOperation_point (s : P.sorts) (x : (A.carrier s).verts) (m j : ℕ) (k : Fin 3) :
    wordGuestOperation A Q (pointWordOp s m j k) (fun _ => .inr x) = .inl (codedStageWord (Q s) x m j k) :=
  rfl

theorem sortedWordLetter_card (ha : ℵ₀ ≤ a) (s : P.sorts) : Cardinal.mk (SortedWordLetter A Q s) ≤ a := by
  have hN : Cardinal.mk (Σ m : ℕ, (Q s).I m) ≤ a :=
    (Cardinal.mk_le_of_injective (stageNameSlot (Q s) ha).injective).trans_eq (Cardinal.mk_ord_toType a)
  have hStage : Cardinal.mk (StageCyclicLetter (Q s)) ≤ a := by
    rw [StageCyclicLetter,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    have hL : Cardinal.mk CyclicLexeme.{u} ≤ a := Cardinal.mk_le_aleph0.trans ha
    exact (add_le_add hN hL).trans_eq (Cardinal.add_eq_self ha)
  rw [SortedWordLetter,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hStage (abBounded_size (A.carrier s))).trans_eq (Cardinal.add_eq_self ha)

def wordSortedGuest (ha : ℵ₀ ≤ a) : SortedSetCode (wordExpansionSig P) a :=
  normalizedSortedSet (S:=wordExpansionSig P) (fun s : P.sorts => SortedWordLetter (P:=P) A Q s) (fun _ => ⟨.inl (.inr cyclicEnd)⟩)
    (sortedWordLetter_card A Q ha) (wordGuestOperation A Q)

theorem wordSortedGuest_reads {b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (H : SortedSetCode (wordExpansionSig P) b) (h : SortedSetReceives (wordSortedGuest A Q ha) H) :
    ∃ e : ∀ s, SortedWordLetter A Q s ↪ H.carrier s, ∀ f x,
      H.operate f (fun i => e ((wordExpansionSig P).input f i) (x i)) =
        e ((wordExpansionSig P).output f) (wordGuestOperation A Q f x) :=
  normalizedSortedSet_read (S:=wordExpansionSig P) (fun s : P.sorts => SortedWordLetter (P:=P) A Q s) _ (sortedWordLetter_card A Q ha) (wordGuestOperation A Q) H h
end Translate

#print axioms wordSortedGuest_reads
end
end IU.Root.Ch17.JointGroups
