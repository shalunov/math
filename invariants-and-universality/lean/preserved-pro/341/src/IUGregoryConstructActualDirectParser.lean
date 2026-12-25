import IUGregoryActualRawAtomUniqueness
import IUGregoryActualDirectParserPhysicalSchema
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- One literal local shape, with neither well-foundedness nor a
truth table supplied. Keep its output in the counted Instruction
type, with both arity and its actual argument map. -/
inductive ActualDirectInstruction (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (n i : ℕ) : Instruction n→Prop
  | atom {k l : ℕ} {a : Fin k→Fin n} : TypedRawAtomTape (E:=E) nums i (nums 0) l a →
      ActualDirectInstruction E nums n i (.relation k l a)
  | neg {b : ℕ} : ModelsSetPair (rawMem E) i (nums 1) b →
      ActualDirectInstruction E nums n i (.neg (b+4))
  | ex {b : ℕ} : ModelsSetPair (rawMem E) i (nums 2) b →
      ActualDirectInstruction E nums n i (.existsOne (b+4))
  | all {c : ℕ} : ModelsSetPair (rawMem E) i (nums 3) c →
      ActualDirectInstruction E nums n i .conjunction

theorem ActualDirectInstruction.exists_iff {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (n i : ℕ) :
    (∃ a,ActualDirectInstruction E nums n i a) ↔
      anyActualDirectShape E nums (nums 0) (nums 1) (nums 2) (nums 3) n i := by
  constructor
  · rintro ⟨a,h⟩
    cases h with
    | atom h => exact Or.inl ⟨_,_,_,h⟩
    | neg h => exact Or.inr (Or.inl ⟨_,h⟩)
    | ex h => exact Or.inr (Or.inr (Or.inl ⟨_,h⟩))
    | all h => exact Or.inr (Or.inr (Or.inr ⟨_,h⟩))
  · rintro (⟨k,l,a,h⟩|⟨b,h⟩|⟨b,h⟩|⟨c,h⟩)
    · exact ⟨_,.atom h⟩
    · exact ⟨_,.neg h⟩
    · exact ⟨_,.ex h⟩
    · exact ⟨_,.all h⟩

private theorem atom_stamp_determines_instruction
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n i k k' l l' : ℕ}
    (H : OmegaStandard E nums omega) {a : Fin k→Fin n} {b : Fin k'→Fin n}
    (ha : TypedRawAtomTape (E:=E) nums i (nums 0) l a)
    (hb : TypedRawAtomTape (E:=E) nums i (nums 0) l' b) :
    Instruction.relation k l a=Instruction.relation k' l' b := by
  obtain ⟨g,hg,hArgs⟩ := ha
  obtain ⟨g',hg',hArgs'⟩ := hb
  obtain ⟨_,hl,hk,hh⟩ := hg.fields_unique hg'
  obtain rfl : k=k' := H.nat_injective hk
  subst l'
  subst g'
  have eq := hArgs.values_unique (fun x y e=>Fin.ext (H.nat_injective e)) hArgs'
  have e : a=b := funext (fun j=>Fin.ext (H.nat_injective (congrFun eq j)))
  subst b
  rfl

theorem ActualDirectInstruction.unique {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n i : ℕ}
    (H : OmegaStandard E nums omega) {a b : Instruction n}
    (ha : ActualDirectInstruction E nums n i a) (hb : ActualDirectInstruction E nums n i b) :
    a=b := by
  have strict {j k x y : ℕ} (different : j≠k)
      (hj : ModelsSetPair (rawMem E) i (nums j) x) (hk : ModelsSetPair (rawMem E) i (nums k) y) : False :=
    different (H.nat_injective (hj.components_unique hk).1)
  cases ha with
  | atom h =>
    cases hb with
    | atom h' => exact atom_stamp_determines_instruction H h h'
    | neg h' => exact ((h.has_tag).elim (fun _ h0=>strict (by decide : 0≠1) h0 h')).elim
    | ex h' => exact ((h.has_tag).elim (fun _ h0=>strict (by decide : 0≠2) h0 h')).elim
    | all h' => exact ((h.has_tag).elim (fun _ h0=>strict (by decide : 0≠3) h0 h')).elim
  | neg h =>
    cases hb with
    | atom h' => exact ((h'.has_tag).elim (fun _ h0=>strict (by decide : 0≠1) h0 h)).elim
    | neg h' => rw [(h.components_unique h').2]
    | ex h' => exact (strict (by decide : 1≠2) h h').elim
    | all h' => exact (strict (by decide : 1≠3) h h').elim
  | ex h =>
    cases hb with
    | atom h' => exact ((h'.has_tag).elim (fun _ h0=>strict (by decide : 0≠2) h0 h)).elim
    | neg h' => exact (strict (by decide : 1≠2) h' h).elim
    | ex h' => rw [(h.components_unique h').2]
    | all h' => exact (strict (by decide : 2≠3) h h').elim
  | all h =>
    cases hb with
    | atom h' => exact ((h'.has_tag).elim (fun _ h0=>strict (by decide : 0≠3) h0 h)).elim
    | neg h' => exact (strict (by decide : 1≠3) h' h).elim
    | ex h' => exact (strict (by decide : 2≠3) h' h).elim
    | all _ => rfl

noncomputable def actualDirectInstructionAt (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (n i : ℕ) : Instruction n :=
  if h : ∃ a,ActualDirectInstruction E nums n i a then h.choose else .neg 1

/-- The four support rows and every physical child box are literal.
There is no independently chosen enumeration on a set conjunction. -/
noncomputable def actualDirectParser (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) : RawBank where
  inst n j :=
    if h : j<4 then trueSupportInstruction n ⟨j,h⟩ else actualDirectInstructionAt E nums n (j-4)
  conjunct _ j a :=
    if h : ∃ c,ModelsSetPair (rawMem E) (j-4) (nums 3) c then
      if rawMem E a h.choose then a+4 else 0
    else 0

theorem actualDirectParser_valid {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) :
    (actualDirectParser E nums).ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3) := by
  refine ⟨?_,fun n i=>?_⟩
  · intro n j
    simp only [actualDirectParser,dite_eq_left j.isLt]
  · have atPhys : (actualDirectParser E nums).inst n (i+4)=actualDirectInstructionAt E nums n i := by
      simp only [actualDirectParser,dite_eq_right (show ¬i+4<4 by omega),Nat.add_sub_cancel]
    have chooseInst {a : Instruction n} (ha : ActualDirectInstruction E nums n i a) :
        actualDirectInstructionAt E nums n i=a := by
      have h : ∃ b,ActualDirectInstruction E nums n i b := ⟨a,ha⟩
      unfold actualDirectInstructionAt
      rw [dite_eq_left h]
      exact ActualDirectInstruction.unique H h.choose_spec ha
    refine ⟨fun k l args h=>atPhys.trans (chooseInst (.atom h)),
      fun b h=>atPhys.trans (chooseInst (.neg h)),fun b h=>atPhys.trans (chooseInst (.ex h)),
      ?_,?_⟩
    · intro c h
      refine ⟨atPhys.trans (chooseInst (.all h)),fun j=>?_⟩
      have e : ∃ c',ModelsSetPair (rawMem E) i (nums 3) c' := ⟨c,h⟩
      have ec : e.choose=c := (e.choose_spec.components_unique h).2
      simp only [actualDirectParser,Nat.add_sub_cancel,dite_eq_left e,ec]
    · intro h
      have e : ¬∃ a,ActualDirectInstruction E nums n i a :=
        fun h'=>h ((ActualDirectInstruction.exists_iff n i).mp h')
      rw [atPhys,actualDirectInstructionAt,dite_eq_right e]

end RawBank
end InvariantsUniversality.GregoryFragment
