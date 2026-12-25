import IUGregoryCanonicalRawTarskiTables
import Mathlib.Data.Fin.VecNotation

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

/-- Old relation symbols are shifted by one. Symbol zero with exactly
two arguments means actual identity, never a freely chosen relation.
No carrier, quotient or cardinality is changed by this expansion. -/
def actualEqualityTape {A : Type u} (R : RelationTape A) (k l : ℕ) : (Fin k→A) → Prop :=
  match l with
  | 0 => match k with
    | 2 => fun t => t 0=t 1
    | _ => fun _ => False
  | l+1 => R k l

/-- Use the same physical frame for the distinguished binary equality
atom and the input language's relation atoms. -/
def Formula.toTaggedRelations : {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .relation 0 ![i,j]
  | _, .relation l e => .relation (l+1) e
  | _, .neg p => .neg p.toTaggedRelations
  | _, .conjunction ps => .conjunction (fun i => (ps i).toTaggedRelations)
  | _, .existsOne p => .existsOne p.toTaggedRelations

theorem Formula.realize_toTaggedRelations {A : Type u} (R : RelationTape A)
    {n : ℕ} (p : Formula n) (t : Fin n→A) :
    p.toTaggedRelations.realize (actualEqualityTape R) t ↔ p.realize R t := by
  induction p with
  | equal i j => simp [Formula.toTaggedRelations,Formula.realize,actualEqualityTape,Function.comp_apply]
  | relation _ _ => rfl
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun j => ih j t)
  | existsOne p ih => exact exists_congr (fun a => ih (Fin.snoc t a))

/-- The physically denoted numeral can live at any raw address of N.
This renumbers those symbol addresses, never the underlying model. -/
def Formula.mapRelationSymbols (address : ℕ→ℕ) : {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .equal i j
  | _, .relation l e => .relation (address l) e
  | _, .neg p => .neg (p.mapRelationSymbols address)
  | _, .conjunction ps => .conjunction (fun i => (ps i).mapRelationSymbols address)
  | _, .existsOne p => .existsOne (p.mapRelationSymbols address)

/-- Converse transport needs actual equality only at the one reserved
binary raw address; unused off-arity symbols are not constrained. -/
theorem Formula.realize_taggedAddresses {A : Type u}
    (address : ℕ→ℕ) (I : RelationTape A)
    (hEq : ∀ t : Fin 2→A, I 2 (address 0) t ↔ t 0=t 1)
    {n : ℕ} (p : Formula n) (t : Fin n→A) :
    (p.toTaggedRelations.mapRelationSymbols address).realize I t ↔
      p.realize (fun k l v => I k (address (l+1)) v) t := by
  induction p with
  | equal i j =>
    simpa [Formula.toTaggedRelations,Formula.mapRelationSymbols,
      Formula.realize,Function.comp_apply] using hEq (t ∘ ![i,j])
  | relation _ _ => rfl
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun j=>ih j t)
  | existsOne p ih => exact exists_congr (fun a=>ih (Fin.snoc t a))

noncomputable def addressEqualityTape {A : Type u} (address : ℕ→ℕ)
    (R : RelationTape A) (k l : ℕ) (t : Fin k→A) : Prop :=
  if h : ∃ j, address j=l then actualEqualityTape R k h.choose t else False

theorem addressEqualityTape_at {A : Type u} (address : ℕ→ℕ)
    (hinj : Injective address) (R : RelationTape A)
    {k : ℕ} (l : ℕ) (t : Fin k→A) :
    addressEqualityTape address R k (address l) t ↔ actualEqualityTape R k l t := by
  have h : ∃ j, address j=address l := ⟨l,rfl⟩
  have he : h.choose=l := hinj h.choose_spec
  simp [addressEqualityTape,h,he]

def RawBank.supportTruth (n : ℕ) : Formula n :=
  .neg (.existsOne (.neg (.equal 0 0)))

theorem RawBank.supportTruth_true {X : Type u} (I : RelationTape X) (n : ℕ)
    (t : Fin n→X) : (supportTruth n).realize I t := by
  simp [supportTruth,Formula.realize]

/-- Read the reserved ground identity relation as actual equality
in arity two. Other arities are false even on an empty carrier. -/
noncomputable def Formula.recoverGroundEquality {n k : ℕ} (e : Fin k→Fin n) : Formula n :=
  if h : k=2 then .equal (e (Fin.cast h.symm 0)) (e (Fin.cast h.symm 1))
  else .neg (RawBank.supportTruth n)

theorem Formula.recoverGroundEquality_correct {X : Type u} (R : RelationTape X)
    {n k : ℕ} (e : Fin k→Fin n) (t : Fin n→X) :
    (Formula.recoverGroundEquality e).realize R t ↔ actualEqualityTape R k 0 (t ∘ e) := by
  rcases k with _ | _ | _ | k <;>
    simp [Formula.recoverGroundEquality,actualEqualityTape,Formula.realize,
      Function.comp_apply,RawBank.supportTruth_true]

/-- Undo one physical relation address. Non-numeral addresses have
the same empty interpretation as in the ground address tape. -/
noncomputable def Formula.recoverPhysicalRelation (addr : ℕ→ℕ) {n k : ℕ}
    (l : ℕ) (e : Fin k→Fin n) : Formula n :=
  if h : ∃ j, addr j=l then
    match h.choose with
    | 0 => Formula.recoverGroundEquality e
    | j+1 => .relation j e
  else .neg (RawBank.supportTruth n)

theorem Formula.recoverPhysicalRelation_correct {X : Type u} (R : RelationTape X)
    (addr : ℕ→ℕ) {n k : ℕ} (l : ℕ) (e : Fin k→Fin n) (t : Fin n→X) :
    (Formula.recoverPhysicalRelation addr l e).realize R t ↔
      addressEqualityTape addr R k l (t ∘ e) := by
  by_cases h : ∃ j, addr j=l
  · simp only [Formula.recoverPhysicalRelation,addressEqualityTape,dite_eq_left h]
    cases hJ : h.choose with
    | zero => simpa only [hJ] using Formula.recoverGroundEquality_correct R e t
    | succ j => simp [actualEqualityTape,Formula.realize]
  · simp [Formula.recoverPhysicalRelation,addressEqualityTape,h,Formula.realize,
      RawBank.supportTruth_true]

/-- Read every actual physical parser formula in the original language:
not merely a relation renaming, because genuine equality is restored. -/
noncomputable def Formula.recoverPhysicalAddresses (addr : ℕ→ℕ) :
    {n : ℕ} → Formula n → Formula n
  | _, .equal i j => .equal i j
  | _, .relation l e => Formula.recoverPhysicalRelation addr l e
  | _, .neg p => .neg (p.recoverPhysicalAddresses addr)
  | _, .conjunction ps => .conjunction (fun j=>(ps j).recoverPhysicalAddresses addr)
  | _, .existsOne p => .existsOne (p.recoverPhysicalAddresses addr)

theorem Formula.realize_recoverPhysicalAddresses {X : Type u} (R : RelationTape X)
    (addr : ℕ→ℕ) {n : ℕ} (p : Formula n) (t : Fin n→X) :
    (p.recoverPhysicalAddresses addr).realize R t ↔
      p.realize (addressEqualityTape addr R) t := by
  induction p with
  | equal _ _ => rfl
  | relation l e => exact Formula.recoverPhysicalRelation_correct R addr l e t
  | neg _ ih => exact not_congr (ih t)
  | conjunction _ ih => exact forall_congr' (fun j=>ih j t)
  | existsOne _ ih => exact exists_congr (fun a=>ih (Fin.snoc t a))

end InvariantsUniversality.GregoryFragment
