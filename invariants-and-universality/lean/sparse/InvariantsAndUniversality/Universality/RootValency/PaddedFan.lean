module

public import InvariantsAndUniversality.Universality.RootValency.RootDecoder

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {V W : Type u}

/-- Separate tags allow a uniformly injective choice of unused padding neighbors. -/
abbrev Padded (V P : Type u) := Sum V (P × Bool)

def paddedAdj (G : SimpleGraph V) (P : Type u) :
    Padded V P → Padded V P → Prop
  | .inl x, .inl y => G.Adj x y
  | x, y => x ≠ y

/-- Pad by a clique joined to the entire original graph. -/
def paddedGraph (G : SimpleGraph V) (P : Type u) : SimpleGraph (Padded V P) where
  Adj := paddedAdj G P
  symm.symm := by
    rintro (x | x) (y | y) h
    · exact h.symm
    · exact Ne.symm h
    · exact Ne.symm h
    · exact Ne.symm h
  loopless.irrefl := by
    rintro (x | x)
    · exact G.loopless.irrefl x
    · exact fun h => h rfl

def coneAdj (G : SimpleGraph V) : Option V → Option V → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some x, some y => G.Adj x y

def coneGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj := coneAdj G
  symm.symm := by
    rintro (_ | x) (_ | y) h
    · exact h
    · trivial
    · trivial
    · exact h.symm
  loopless.irrefl := by
    rintro (_ | x)
    · exact id
    · exact G.loopless.irrefl x

abbrev PaddedFan (V P : Type u) := Option (Padded V P)

def paddedFan (G : SimpleGraph V) (P : Type u) : SimpleGraph (PaddedFan V P) :=
  coneGraph (paddedGraph G P)

def intoPaddedFan (G : SimpleGraph V) (P : Type u) : G ↪g paddedFan G P where
  toFun x := some (.inl x)
  inj' := fun _ _ h => Sum.inl.inj (Option.some.inj h)
  map_rel_iff' := by intro x y; rfl

def spareBit (x : Padded V P) : Bool :=
  match x with
  | .inl _ => false
  | .inr p => !p.2

private theorem paddedAdj_spareBit (G : SimpleGraph V) (P : Type u) (x : Padded V P)
    (p : P) : paddedAdj G P x (.inr (p, spareBit x)) := by
  rcases x with x | ⟨q, t⟩
  · intro h
    cases h
  · change (Sum.inr (q, t) : Padded V P) ≠ Sum.inr (p, !t)
    intro h
    have he : t = !t := congrArg Prod.snd (Sum.inr.inj h)
    cases t <;> simp at he

theorem mk_paddedFan (P : Type u) (hP : ℵ₀ ≤ Cardinal.mk P)
    (hV : Cardinal.mk V ≤ Cardinal.mk P) : Cardinal.mk (PaddedFan V P) = Cardinal.mk P := by
  simp only [PaddedFan, Padded, Cardinal.mk_option, Cardinal.mk_sum, Cardinal.mk_prod,
    Cardinal.lift_id, Cardinal.lift_id', Cardinal.lift_two, Cardinal.mk_bool]
  have hTwo : (2 : Cardinal.{u}) ≤ Cardinal.mk P := by
    simpa using (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hP
  have hOne : (1 : Cardinal.{u}) ≤ Cardinal.mk P := by
    simpa using (Cardinal.natCast_lt_aleph0 (n := 1)).le.trans hP
  rw [Cardinal.mul_eq_left hP hTwo (by simp),
    Cardinal.add_eq_right hP hV, Cardinal.add_eq_left hP hOne]

/-- Each vertex of a padded capped branch, including its hub, has the scale's exact degree. -/
theorem valency_paddedFan (G : SimpleGraph V) (P : Type u)
    (hP : ℵ₀ ≤ Cardinal.mk P) (hV : Cardinal.mk V ≤ Cardinal.mk P)
    (x : PaddedFan V P) : valency (paddedFan G P) x = Cardinal.mk P := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans
    (mk_paddedFan P hP hV).le) ?_
  let j : P → (paddedFan G P).neighborSet x :=
    fun p =>
      match x with
      | none => ⟨some (.inr (p, false)), trivial⟩
      | some y => ⟨some (.inr (p, spareBit y)), paddedAdj_spareBit G P y p⟩
  have hij : Function.Injective j := by
    cases x <;> intro p q h
    all_goals
      have h' := congrArg Subtype.val h
      exact congrArg Prod.fst (Sum.inr.inj (Option.some.inj h'))
  exact Cardinal.mk_le_of_injective hij

#print axioms intoPaddedFan
#print axioms mk_paddedFan
#print axioms valency_paddedFan

end IU.Root
