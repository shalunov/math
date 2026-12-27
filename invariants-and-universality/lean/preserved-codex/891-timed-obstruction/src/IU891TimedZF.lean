import IU891ReverseZF
import IU892MAD

/-! The membership structure for small tests, on the original carrier.
    The language homomorphism preserves the actual interpreted relation.
    Replacement reorders the two distinguished slots, leaving every
    parameter fixed. Both schemas then use the checked ReverseZF compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
open FirstOrder FirstOrder.Language
open IU.SmallTests
open IU823FO (Model)
open InvariantsUniversality
namespace IU891.Timed
universe u

@[instance_reducible] def structureOf (M : Model.{u}) : L.Structure M.obj where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} R => match R with
    | Rel.member => fun t => M.mem (t 0) (t 1)

attribute [local instance] structureOf IU891.ReverseZF.structureOf

def toHistory : L →ᴸ Internal884.lang where
  onFunction := fun {_} f => nomatch f
  onRelation := fun {_} r => match r with
    | Rel.member => Internal884.Relation.mem

local instance expansion (M : Model.{u}) : toHistory.IsExpansionOn M.obj where
  map_onFunction := fun {_} f => nomatch f
  map_onRelation := by
    intro n r
    change Rel n at r
    cases r
    intro x
    rfl

variable (M : Model.{u})

theorem in_eq : @In M.obj (structureOf M) = M.mem := rfl

theorem unary (p : M.obj → Prop) (dp : Def1 p) :
    Internal884.FO (fun e : Unit → M.obj => p (e ())) := by
  obtain ⟨φ,h⟩ := dp
  refine ⟨toHistory.onFormula φ,fun e => (toHistory.realize_onFormula φ).trans ?_⟩
  have a : e = fun _ => e () := by funext i; cases i; rfl
  exact (show (φ.Realize (Sum.elim id e)) ↔ p (e ()) from by
    simpa only [← a] using h (e ()))

def slots : (M.obj ⊕ Unit) ⊕ Unit → M.obj ⊕ Bool
  | .inl (.inl x) => .inl x
  | .inl (.inr _) => .inr false
  | .inr _ => .inr true

theorem binary (p : M.obj → M.obj → Prop) (dp : Def2 p) :
    Internal884.FO (fun e : Bool → M.obj => p (e false) (e true)) := by
  obtain ⟨φ,h⟩ := dp
  refine ⟨(toHistory.onFormula φ).relabel (slots M),fun e => ?_⟩
  have a : Sum.elim id e ∘ slots M =
      Sum.elim (Sum.elim id (fun _ => e false)) (fun _ => e true) := by
    funext i
    rcases i with (x|u)|v <;> rfl
  rw [Formula.realize_relabel,a,toHistory.realize_onFormula]
  exact h _ _

theorem empty_eq {x : M.obj} (e : EmptySet x) : x = M.empty :=
  M.ext _ _ fun i => iff_of_false (e i) (M.empty_spec i)

theorem succ_eq {s i : M.obj} (e : Succ s i) : s = M.succ i :=
  (ReverseZF.succ_iff M i s).mp e

theorem omega : Omega M.omega := by
  refine ⟨⟨⟨M.empty,M.empty_spec,M.infinity.1.1⟩,?_⟩,?_⟩
  · intro i s hi e
    rw [succ_eq M e]
    exact M.infinity.1.2 _ hi
  · rintro a ⟨⟨z,hz,h⟩,closed⟩
    rw [empty_eq M hz] at h
    exact M.infinity.2 a ⟨h,fun i hi => closed i _ hi (ReverseZF.succ_spec M i)⟩

theorem zf : @ZF M.obj (structureOf M) where
  ext := fun {a b} h => M.ext a b h
  empty := ⟨M.empty,M.empty_spec⟩
  pair := fun a b => ⟨M.pair a b,M.pair_spec a b⟩
  union := fun a => ⟨M.sUnion a,M.union_spec a⟩
  power := fun a => ⟨M.power a,M.power_spec a⟩
  infinity := ⟨M.omega,(omega M).1⟩
  foundation := by
    rintro a ⟨x,hx⟩
    exact M.foundation a (fun e => M.empty_spec x (e ▸ hx))
  sep := fun a p d => ReverseZF.separation M a p (unary M p d)
  repl := fun a p d => ReverseZF.replacement M a p (binary M p d)

end IU891.Timed
