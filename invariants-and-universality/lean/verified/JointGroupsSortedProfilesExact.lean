module
public import JointGroupsSortedSetNormalizeExact
public import UniformArrayPackingExact
public import JointGroupsUpperBudgetExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev InputOccurrence (P : SortedOperationSignature.{u}) := Σ f : P.Sym, Fin (P.arity f)
abbrev StageProfile (P : SortedOperationSignature.{u}) (b : Cardinal.{u}) :=
  Slot b × (InputOccurrence P → Slot b)

def blankStageProfile (P : SortedOperationSignature.{u}) {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) : StageProfile P b :=
  (zeroSlot hb,fun _ => zeroSlot hb)

theorem stageProfile_card {P : SortedOperationSignature.{u}} [Countable P.Sym] {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) : Cardinal.mk (StageProfile P b) ≤ b := by
  apply slot_card_pair hb (Cardinal.mk_ord_toType b).le
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
  exact (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hb)) Cardinal.mk_le_aleph0).trans_eq hpow

structure SortedProfileDecoders (P : SortedOperationSignature.{u}) (a b q : Cardinal.{u}) where
  decode : ∀ f : P.Sym, Slot q → (Fin (P.arity f) → Slot b) → Slot b
  witness : ∀ (f : P.Sym) (T : Array (P.arity f) a (Slot b)), ∃ (j : Slot q) (L : Fin (P.arity f) → Slot a → Slot b),
    ∀ w, decode f j (fun i => L i (w i)) = T w

def uniformBitNumber (a b : Cardinal.{u}) : Cardinal.{u} := ArrayNumber 2 a b Bitslot.{u}

theorem uniformBitNumber_pos {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    1 ≤ uniformBitNumber a b := by
  have hCov := (arrayCover_iff_number (r:=2) ha hab (X:=Bitslot.{u}) _).mpr le_rfl
  exact cofinalAt_one_le (fun _ => ⟨false⟩) hCov

def numberSlot {q : Cardinal.{u}} (h : 1 ≤ q) : Slot q :=
  toOrdinalSlots ((by simp : Cardinal.mk (PUnit.{u+1}) = 1).trans_le h) PUnit.unit

theorem numberSlot_nonempty {q : Cardinal.{u}} (h : 1 ≤ q) : Nonempty (Slot q) :=
  ⟨numberSlot h⟩

theorem uniformBitNumber_one_or_infinite {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    uniformBitNumber a b = 1 ∨ ℵ₀ ≤ uniformBitNumber a b := by
  by_cases h : ℵ₀ ≤ uniformBitNumber a b
  · exact Or.inr h
  · have hCov := (arrayCover_iff_number (r:=2) ha hab (X:=Bitslot.{u}) _).mpr le_rfl
    have h1 := arrayCover_finite_one (ha.trans hab) (lt_of_not_ge h) (0 : Fin 2) hCov
    exact Or.inl (le_antisymm ((arrayCover_iff_number ha hab _).mp h1) (uniformBitNumber_pos ha hab))

theorem profile_decoders_of_bit_eq {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hEq : ArrayNumber 2 a b (Slot b) = uniformBitNumber a b) :
    Nonempty (SortedProfileDecoders P a b (uniformBitNumber a b)) := by
  let q := uniformBitNumber a b
  let hb := ha.trans hab
  let : Nonempty (Slot b) := slot_nonempty hb
  have hMake (n : ℕ) (hn : 0 < n) :
      ∃ F : Slot q → Array n b (Slot b), ∀ T : Array n a (Slot b), ∃ (j : Slot q) (L : Fin n → Slot a → Slot b),
        ∀ w, F j (fun i => L i (w i)) = T w := by
    by_cases h₂ : 2 ≤ n
    · have hnum : ArrayNumber n a b (Slot b) = q :=
        (color_arity_reductions h₂ ha hab).2.2.2.1.trans hEq
      have hCover : ArrayCover n a b (Slot b) q :=
        (arrayCover_iff_number ha hab q).mpr hnum.le
      obtain ⟨S,hS,hC⟩ := hCover
      obtain ⟨G,hG,_⟩ := hC (fun _ => zeroSlot hb)
      let : Nonempty S := ⟨⟨G,hG⟩⟩
      let F (p : Slot q) : Array n b (Slot b) := (Function.invFun (toOrdinalSlots hS) p).val
      refine ⟨F,fun T => ?_⟩
      obtain ⟨G,hG,L,hL⟩ := hC T
      refine ⟨toOrdinalSlots hS ⟨G,hG⟩,L,fun w => ?_⟩
      unfold F
      rw [Function.leftInverse_invFun (toOrdinalSlots hS).injective]
      exact hL w
    · have h₁ : n = 1 := by omega
      subst n
      let F (_ : Slot q) (v : Fin 1 → Slot b) := v 0
      refine ⟨F,fun T => ⟨numberSlot (uniformBitNumber_pos ha hab),fun _ x => T (fun _ => x),fun w => ?_⟩⟩
      change T (fun _ => w 0) = T w
      congr 1
      funext i
      exact congrArg w (Subsingleton.elim 0 i)
  choose f hf using fun f : P.Sym => hMake (P.arity f) (P.positive f)
  exact ⟨⟨f,hf⟩⟩

section Stages
variable {P : SortedOperationSignature.{u}} {a b q : Cardinal.{u}}
variable (D : SortedProfileDecoders P a b q) (hb : ℵ₀ ≤ b)
variable (hProf : Cardinal.mk (StageProfile P b) ≤ b)

def decodedProfile (f : P.Sym) (d : Slot q) (x : Fin (P.arity f) → Slot b) : StageProfile P b :=
  let : Nonempty (StageProfile P b) := ⟨blankStageProfile P hb⟩
  Function.invFun (toOrdinalSlots hProf) (D.decode f d x)

variable (A : SortedSetCode P a)

abbrev GuestProfile := ∀ s, A.carrier s → StageProfile P b

def rawProfileTable (old : GuestProfile A (b:=b)) (f : P.Sym) (w : Fin (P.arity f) → Slot a) :
    Slot b :=
  if h : ∀ i, w i ∈ A.carrier (P.input f i) then
    toOrdinalSlots hProf (old (P.output f) (A.operate f (fun i => ⟨w i,h i⟩)))
  else zeroSlot hb

structure ProfileStage (old : GuestProfile A (b:=b)) where
  choices : P.Sym → Slot q
  next : GuestProfile A (b:=b)
  keep : ∀ s x, (next s x).1 = (old s x).1
  sound : ∀ (f : P.Sym) (x : ∀ i, A.carrier (P.input f i)),
    decodedProfile D hb hProf f (choices f) (fun i => (next (P.input f i) (x i)).2 ⟨f,i⟩) =
      old (P.output f) (A.operate f x)

def profileRound (old : GuestProfile A (b:=b)) : ProfileStage D hb hProf A old := by
  choose d L h using fun f => D.witness f (rawProfileTable hb hProf A old f)
  let N (s : P.sorts) (x : A.carrier s) : StageProfile P b :=
    ((old s x).1,fun a => if P.input a.1 a.2 = s then L a.1 a.2 x.val else zeroSlot hb)
  refine ⟨d,N,fun _ _ => rfl,fun f x => ?_⟩
  let w (i : Fin (P.arity f)) : Slot a := (x i).val
  have hw : ∀ i, w i ∈ A.carrier (P.input f i) := fun i => (x i).property
  have hF := h f w
  change D.decode f (d f) (fun i => L f i (w i)) =
    (if h : ∀ i, w i ∈ A.carrier (P.input f i) then toOrdinalSlots hProf
      (old (P.output f) (A.operate f (fun i => ⟨w i,h i⟩))) else zeroSlot hb) at hF
  rw [dite_eq_left hw] at hF
  let : Nonempty (StageProfile P b) := ⟨blankStageProfile P hb⟩
  change Function.invFun (toOrdinalSlots hProf) (D.decode f (d f)
    (fun i => if P.input f i = P.input f i then L f i (w i) else zeroSlot hb)) = _
  simp only [ite_true, hF]
  exact Function.leftInverse_invFun (toOrdinalSlots hProf).injective _
end Stages

#print axioms profile_decoders_of_bit_eq
#print axioms profileRound
end
end IU.Root.Ch17.JointGroups
