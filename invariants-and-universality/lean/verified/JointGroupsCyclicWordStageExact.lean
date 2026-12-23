module
public import JointGroupsCyclicWordReadExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem receiveCyclicWord_empty {b : Cardinal.{u}} (marker : CyclicLexeme.{u} → Slot b) :
    receiveCyclicWord marker (fun _ _ => marker cyclicEnd) = 0 := by
  have h : ∃ i : ℕ, (fun _ => marker cyclicEnd) i = marker cyclicEnd := ⟨0,rfl⟩
  have hN : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)
  unfold receiveCyclicWord
  rw [dite_eq_left h,hN]
  simp [receiveCyclicWordN]

section MovingStage
variable {A : Type u} [AddCommGroup A] {a b : Cardinal.{u}} {S : AdditiveStages A}
variable (Q : StageCyclicPresentation A S a)

abbrev StageCyclicLetter := (Σ m : ℕ, Q.I m) ⊕ CyclicLexeme.{u}

def selectStageCyclicLetter (m : ℕ) : Q.I m ⊕ CyclicLexeme.{u} ↪ StageCyclicLetter Q :=
  ⟨Sum.map (fun i => ⟨m,i⟩) id,fun x y h => by
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective h)).2)
      | inr c => contradiction
    | inr c =>
      cases y with
      | inl j => contradiction
      | inr d => exact congrArg Sum.inr (Sum.inr_injective h)⟩

def codedStageWord (x : A) (m j : ℕ) (k : Fin 3) : StageCyclicLetter Q :=
  if h : x ∈ S.level m then
    selectStageCyclicLetter Q m (cyclicWord ((Q.iso m).symm ⟨x,h⟩) j k)
  else .inr cyclicEnd

def namedStageReindex (e : StageCyclicLetter Q ↪ Slot b) (m : ℕ) :
    S.level m →+ CyclicUniformBank b :=
  (cyclicReindex (labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e))
    (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl)).comp (Q.iso m).symm.toAddMonoidHom

theorem namedStageReindex_splits (e : StageCyclicLetter Q ↪ Slot b) (m : ℕ) :
    ∃ r : CyclicUniformBank b →+ S.level m, Function.LeftInverse r (namedStageReindex Q e m) := by
  obtain ⟨r,hr⟩ := cyclicReindex_splits (labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e))
    (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl)
  refine ⟨(Q.iso m).toAddMonoidHom.comp r,fun x => ?_⟩
  change Q.iso m (r (cyclicReindex (labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e))
    (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl) ((Q.iso m).symm x))) = x
  rw [hr,(Q.iso m).apply_symm_apply]

theorem namedStageReindex_on_gen (e : StageCyclicLetter Q ↪ Slot b) (m : ℕ) (i : Q.I m) :
    namedStageReindex Q e m (Q.gen m i) =
      DirectSum.of (fun j : Slot b × ℕ => IntCyclic j.2) (e (.inl ⟨m,i⟩),Q.ord m i)
        (intCyclicOne (Q.ord m i)) := by
  let E := labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e)
  change cyclicReindex E (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl)
    ((Q.iso m).symm (Q.iso m (DirectSum.of (fun i => IntCyclic (Q.ord m i)) i
        (intCyclicOne (Q.ord m i))))) = _
  rw [(Q.iso m).symm_apply_apply]
  exact cyclicReindex_one E (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl) i

theorem codedStageWord_receives (e : StageCyclicLetter Q ↪ Slot b) (x : A) (m : ℕ) :
    receiveCyclicWord (fun c => e (.inr c)) (fun j k => e (codedStageWord Q x m j k)) =
      S.threadValue (namedStageReindex Q e) x m := by
  by_cases hx : x ∈ S.level m
  · rw [S.threadValue_in _ x m hx]
    have hEq : (fun j k => e (codedStageWord Q x m j k)) =
        fun j k => ((selectStageCyclicLetter Q m).trans e)
          (cyclicWord ((Q.iso m).symm ⟨x,hx⟩) j k) := by
      funext j k
      rw [codedStageWord,dite_eq_left hx]
      rfl
    rw [hEq]
    exact receiveCyclicWord_correct _ ((selectStageCyclicLetter Q m).trans e)
  · have hue : (fun j k => e (codedStageWord Q x m j k)) = fun _ _ => e (.inr cyclicEnd) := by
      funext j k
      rw [codedStageWord,dite_eq_right hx]
    rw [hue,receiveCyclicWord_empty]
    unfold AdditiveStages.threadValue
    rw [dite_eq_right hx]

theorem sequence_read_cyclic_words (e : StageCyclicLetter Q ↪ Slot b) (x : A)
    (p : ℕ → ℕ → Fin 3 → Slot b) (hp : ∀ m j k, p m j k = e (codedStageWord Q x m j k)) :
    sequenceMk (fun m => receiveCyclicWord (fun c => e (.inr c)) (p m)) =
      S.seqEmbedding (namedStageReindex Q e) x := by
  apply congrArg sequenceMk
  funext m
  rw [show p m = (fun j k => e (codedStageWord Q x m j k)) from funext (fun j => funext (hp m j))]
  exact codedStageWord_receives Q e x m
end MovingStage

#print axioms sequence_read_cyclic_words
end
end IU.Root.Ch17.JointGroups
