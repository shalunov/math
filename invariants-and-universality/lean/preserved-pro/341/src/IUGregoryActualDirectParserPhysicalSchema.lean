import IUGregoryActualCanonicalSharedTypedRawShape
import IUGregoryCanonicalRawTarskiTables

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

def RawSatisfies {D : Type u} (R : RelationTape D) (p : Formula 0) : Prop :=
  p.realize R (fun i=>Fin.elim0 i)

abbrev RelationBits := ∀ k, ℕ→(Fin k→ℕ)→Bool
def readRelationBits (r : RelationBits) : RelationTape ℕ :=
  fun k l t => r k l t = true

def ExactRawPairing (R : ℕ→ℕ→Prop) : Prop :=
  ∀ a b, ∃ c, ∀ x, R x c ↔ x=a ∨ x=b

/-- Only slots below four are auxiliary. The translated physical
record at address i is always at truth-table position i+4. -/
def RawBank.trueSupportInstruction : (n : ℕ) → Fin 4 → Instruction n
  | n, j => if j.val=0 then .neg 1 else if j.val=1 then .existsOne 2 else
    if j.val=2 then .neg 3 else
      match n with
      | 0 => .neg 1
      | _+1 => .equal 0 0

def RawBank.HasTrueSupport (D : RawBank) : Prop :=
  ∀ n (j : Fin 4), D.inst n j.val = trueSupportInstruction n j

theorem RawBank.HasTrueSupport.slot0_true {D : RawBank} (hs : D.HasTrueSupport)
    {I : RelationTape ℕ} {T : RawTruth} (hT : D.validTruth I T)
    (n : ℕ) (v : Fin n→ℕ) : T n 0 v=true := by
  have s3 : D.inst (n+1) 3 = .equal 0 0 := hs (n+1) (3:Fin 4)
  have s2 : D.inst (n+1) 2 = .neg 3 := hs (n+1) (2:Fin 4)
  have s1 : D.inst n 1 = .existsOne 2 := hs n (1:Fin 4)
  have s0 : D.inst n 0 = .neg 1 := hs n (0:Fin 4)
  have h3 (s : Fin (n+1)→ℕ) : T (n+1) 3 s=true :=
    (hT _ _ s).mpr (by rw [s3]; rfl)
  have h2 (s : Fin (n+1)→ℕ) : ¬ T (n+1) 2 s=true := by
    intro he
    have hn := (hT _ _ s).mp he
    rw [s2] at hn
    exact hn (h3 s)
  have h1 : ¬ T n 1 v=true := by
    intro he
    have hu := (hT _ _ v).mp he
    rw [s1] at hu
    obtain ⟨a,ha⟩ := hu
    exact h2 (Fin.snoc v a) ha
  apply (hT _ _ v).mpr
  rw [s0]
  exact h1

/-- Whether any genuine local shape fits this physical record. No
recursive well-foundedness assertion appears in this Borel test. -/
def anyActualDirectShape (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (atom neg binder all n i : ℕ) : Prop :=
  (∃ (k l : ℕ) (args : Fin k→Fin n), TypedRawAtomTape (E:=E) nums i atom l args) ∨
  (∃ body, ModelsSetPair (rawMem E) i neg body) ∨
  (∃ body, ModelsSetPair (rawMem E) i binder body) ∨
  (∃ body, ModelsSetPair (rawMem E) i all body)

/-- Borel-recognizable constraints on a witness decoder; all actual
local frame matches must be honored, including the conjunction's
full set of physical children. Unmatched records evaluate as True.
There is no assertion that a raw candidate is well founded. -/
def RawBank.ValidDirectParser (D : RawBank) (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (atom neg binder all : ℕ) : Prop :=
  D.HasTrueSupport ∧
  ∀ n i,
    (∀ k l (arg : Fin k→Fin n), TypedRawAtomTape (E:=E) nums i atom l arg →
      D.inst n (i+4) = .relation k l arg) ∧
    (∀ body, ModelsSetPair (rawMem E) i neg body → D.inst n (i+4)=.neg (body+4)) ∧
    (∀ body, ModelsSetPair (rawMem E) i binder body → D.inst n (i+4)=.existsOne (body+4)) ∧
    (∀ body, ModelsSetPair (rawMem E) i all body → D.inst n (i+4)=.conjunction ∧
      ∀ j, D.conjunct n (i+4) j = if rawMem E j body then j+4 else 0) ∧
    (¬ anyActualDirectShape E nums atom neg binder all n i → D.inst n (i+4)=.neg 1)

end InvariantsUniversality.GregoryFragment
