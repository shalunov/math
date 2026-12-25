import IUGregoryAdmissibleBaseCommitment
import IUGregoryHenkinLimitOfCommitments

open Set Function Filter
open scoped Classical

universe u

namespace InvariantsUniversality.GregoryFragment

/-- Syntactically pure equality, unlike a contradiction built using
a dummy nullary relation. It is false on every carrier. -/
def Formula.pureFalse (n : ℕ) : Formula n :=
  .existsOne ((Formula.equal (Fin.last n) (Fin.last n)).neg)

theorem Formula.realize_pureFalse {D : Type u} (I : RelationTape D) {n : ℕ}
    (t : Fin n→D) : (Formula.pureFalse n).realize I t ↔ False := by
  simp [Formula.pureFalse,Formula.realize]

/-- A finite list of the actual old names and one genuine acceptable
commitment at that list. Legal carries the independently specified
admissible syntax provenance, not any existence of a model. Repeated
parameters are allowed: the whole equality diagram is forced at once. -/
structure NamedCommitment {D : Type u} (P : SubformulaFragment) (red : TapeReduct.{u})
    (R : RelationTape D) (Legal : (n : ℕ) → Set (Formula n) → Prop) where
  width : ℕ
  names : Fin width → D
  theory : Set (Formula width)
  legal : Legal width theory
  acceptable : AcceptableCommitment P red R theory names
  exactNames : ∀ (X : Type u) (I : RelationTape X) (s : Fin width→X),
    theoryRealizes theory I s → ∀ i j, s i=s j ↔ names i=names j

namespace NamedCommitment

variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

/-- A stage extends a previous one through actual fixed input slots,
in every genuine provisional model. The lane may choose its own
literal syntax witness for this extension. -/
def Refines (b a : State) : Prop :=
  ∃ j : Fin a.width→Fin b.width, b.names ∘ j = a.names ∧
    ∀ (X : Type u) (I : RelationTape X) (s : Fin b.width→X),
      theoryRealizes b.theory I s → theoryRealizes a.theory I (s ∘ j)

theorem refines_refl (a : State) : a.Refines a :=
  ⟨id,rfl,fun _ _ _ h=>h⟩

theorem refines_trans {a b c : State} (hc : c.Refines b) (hb : b.Refines a) : c.Refines a := by
  obtain ⟨j,hj,hc⟩ := hc
  obtain ⟨k,hk,hb⟩ := hb
  refine ⟨j∘k,?_,fun X I s hs=>hb X I (s∘j) (hc X I s hs)⟩
  change (c.names ∘ j) ∘ k = a.names
  rw [hj,hk]

/-- A request is recorded with its actual old parameters, not with a
fresh arbitrary list in each provisional model. -/
def Forces (A : State) {n : ℕ} (p : Formula n) (t : Fin n→D) : Prop :=
  ∃ j : Fin n→Fin A.width, A.names ∘ j=t ∧
    ∀ (X : Type u) (I : RelationTape X) (s : Fin A.width→X),
      theoryRealizes A.theory I s → p.realize I (s∘j)

theorem Forces.mono {A B : State} (hB : B.Refines A)
    {n : ℕ} {p : Formula n} {t : Fin n→D} (h : A.Forces p t) : B.Forces p t := by
  obtain ⟨i,hi,hR⟩ := hB
  obtain ⟨j,hj,hF⟩ := h
  refine ⟨i∘j,?_,fun X I s hs=>hF X I (s∘i) (hR X I s hs)⟩
  change (B.names ∘ i) ∘ j=t
  rw [hi,hj]

theorem forces_own (A : State) {p : Formula A.width} (hp : p∈A.theory) :
    A.Forces p A.names :=
  ⟨id,rfl,fun _ _ _ h=>h p hp⟩

theorem named_mono {A B : State} (hB : B.Refines A) {a : D} :
    a∈range A.names → a∈range B.names := by
  obtain ⟨j,hj,_⟩ := hB
  rintro ⟨i,rfl⟩
  exact ⟨j i,congrFun hj i⟩

/-- A genuine provisional model on its own carrier, with the finite
assignment and a default for not-yet-named elements. -/
structure Reading (A : State) where
  Carrier : Type u
  tape : RelationTape Carrier
  slots : Fin A.width→Carrier
  default : Carrier
  realizes : theoryRealizes A.theory tape slots

theorem hasReading (A : State) (hpos : 0<A.width)
    (hFalse : Formula.pureFalse A.width ∈ P.formulas A.width) :
    Nonempty A.Reading := by
  by_contra hn
  have hCons : BaseConsequence red A.theory (Formula.pureFalse A.width) := by
    intro X I s h
    exact False.elim (hn ⟨⟨X,I,s,s ⟨0,hpos⟩,h⟩⟩)
  exact (Formula.realize_pureFalse R A.names).mp (A.acceptable _ hFalse hCons)

noncomputable def Reading.readName {A : State} (B : A.Reading) (a : D) : B.Carrier :=
  if h : ∃ i,A.names i=a then B.slots h.choose else B.default

theorem Reading.readName_named {A : State} (B : A.Reading) (i : Fin A.width) :
    B.readName (A.names i)=B.slots i := by
  have h : ∃ j,A.names j=A.names i := ⟨i,rfl⟩
  rw [readName,dite_eq_left h]
  exact (A.exactNames _ _ _ B.realizes _ _).mpr h.choose_spec

theorem Reading.readName_eq {A : State} (B : A.Reading) {a b : D}
    (ha : a∈range A.names) (hb : b∈range A.names) :
    B.readName a=B.readName b ↔ a=b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rw [B.readName_named,B.readName_named]
  exact A.exactNames _ _ _ B.realizes i j

theorem Reading.read_forced {A : State} (B : A.Reading)
    {n : ℕ} {p : Formula n} {t : Fin n→D} (h : A.Forces p t) :
    p.realize B.tape (B.readName ∘ t) := by
  obtain ⟨j,hj,hp⟩ := h
  have hnames : B.readName ∘ t=B.slots ∘ j := by
    funext i
    change B.readName (t i)=B.slots (j i)
    rw [← congrFun hj i]
    exact B.readName_named (j i)
  rw [hnames]
  exact hp _ _ _ B.realizes

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.Forces.mono
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.hasReading
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.Reading.read_forced
