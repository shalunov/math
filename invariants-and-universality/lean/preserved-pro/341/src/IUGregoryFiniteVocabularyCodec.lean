import IUGregorySameDomainPairTape
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Denumerable

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Four extra predicates (of arities 1,2,3,2) suffice to represent
an arbitrary countable relation tape on the same underlying set. -/
structure FiniteTapeCodec (D : Type u) where
  zero : D → Prop
  next : D → D → Prop
  cons : D → D → D → Prop
  table : D → D → Prop

namespace FiniteTapeCodec

def number {D : Type u} (C : FiniteTapeCodec D) : ℕ → D → Prop
  | 0, x => C.zero x
  | n+1, x => ∃ y, C.number n y ∧ C.next y x

def tuple {D : Type u} (C : FiniteTapeCodec D) : (k : ℕ) → (Fin k → D) → D → Prop
  | 0, _, x => C.zero x
  | k+1, t, x => ∃ y, C.tuple k (t ∘ Fin.castSucc) y ∧ C.cons y (t (Fin.last k)) x

def interpret {D : Type u} (C : FiniteTapeCodec D) : RelationTape D :=
  fun k l t => ∃ a b, C.number (Nat.pair k l) a ∧ C.tuple k t b ∧ C.table a b

def pack {D : Type u} (z : D) (pair : D × D → D) : (k : ℕ) → (Fin k → D) → D
  | 0, _ => z
  | k+1, t => pair (pack z pair k (t ∘ Fin.castSucc),t (Fin.last k))

private theorem pack_injective {D : Type u} (z : D) (pair : D × D → D)
    (hp : Injective pair) (k : ℕ) : Injective (pack z pair k) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro t s h
    have e := hp h
    have e₁ := ih (congrArg Prod.fst e)
    have e₂ : t (Fin.last k) = s (Fin.last k) := congrArg Prod.snd e
    funext i
    exact Fin.lastCases e₂ (fun j => congrFun e₁ j) i

def canonical {D : Type u} (n : ℕ ↪ D) (pair : D × D → D)
    (S : RelationTape D) : FiniteTapeCodec D where
  zero := fun x => x=n 0
  next := fun x y => ∃ i, x=n i ∧ y=n (i+1)
  cons := fun x y z => z=pair (x,y)
  table := fun x y => ∃ (k l : ℕ) (t : Fin k → D),
    x=n (Nat.pair k l) ∧ y=pack (n 0) pair k t ∧ S k l t

theorem canonical_number {D : Type u} (n : ℕ ↪ D) (pair : D × D → D) (S : RelationTape D)
    (k : ℕ) (a : D) :
    (canonical n pair S).number k a ↔ a=n k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (∃ x, (canonical n pair S).number k x ∧ ∃ i, x=n i ∧ a=n (i+1)) ↔ a=n (k+1)
    constructor
    · rintro ⟨x,hx,i,hi,ha⟩
      have e : i=k := n.injective (hi.symm.trans ((ih x).mp hx))
      exact e ▸ ha
    · intro h
      exact ⟨n k,(ih _).mpr rfl,k,rfl,h⟩

theorem canonical_tuple {D : Type u} (n : ℕ ↪ D) (pair : D × D → D) (S : RelationTape D)
    (k : ℕ) (t : Fin k → D) (a : D) :
    (canonical n pair S).tuple k t a ↔ a=pack (n 0) pair k t := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (∃ y, (canonical n pair S).tuple k (t ∘ Fin.castSucc) y ∧
      a=pair (y,t (Fin.last k))) ↔ a=pair (pack (n 0) pair k (t ∘ Fin.castSucc),t (Fin.last k))
    constructor
    · rintro ⟨y,hy,ha⟩
      exact ((ih _ _).mp hy) ▸ ha
    · intro h
      exact ⟨_, (ih _ _).mpr rfl,h⟩

theorem canonical_interpret {D : Type u} (n : ℕ ↪ D) (pair : D × D → D)
    (hp : Injective pair) (S : RelationTape D) :
    (canonical n pair S).interpret = S := by
  funext k l t
  apply propext
  change (∃ a b, (canonical n pair S).number (Nat.pair k l) a ∧
    (canonical n pair S).tuple k t b ∧ ∃ (k' l' : ℕ) (t' : Fin k' → D),
      a=n (Nat.pair k' l') ∧ b=pack (n 0) pair k' t' ∧ S k' l' t') ↔ _
  simp only [canonical_number,canonical_tuple]
  constructor
  · rintro ⟨a,b,ha,hb,k',l',t',ha',hb',ht'⟩
    have e : (k,l)=(k',l') := Nat.pairEquiv.injective (n.injective (ha.symm.trans ha'))
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    cases e₁
    cases e₂
    exact (pack_injective (n 0) pair hp _ (hb.symm.trans hb')).symm ▸ ht'
  · intro h
    exact ⟨_,_,rfl,rfl,k,l,t,rfl,rfl,h⟩

/-- Every actual countable infinite new model can be encoded over the
same carrier by a fixed finite relational vocabulary. -/
theorem represent_every_countable_infinite_tape {D : Type u} [Countable D] [Infinite D]
    (S : RelationTape D) : ∃ C : FiniteTapeCodec D, C.interpret = S := by
  obtain ⟨e⟩ : Nonempty (D ≃ ℕ) := nonempty_equiv_of_countable
  let p : (D×D) ≃ D := ((e.prodCongr e).trans Nat.pairEquiv).trans e.symm
  exact ⟨canonical e.symm.toEmbedding p S,canonical_interpret _ _ p.injective S⟩

end FiniteTapeCodec
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.FiniteTapeCodec.canonical_interpret
#print axioms InvariantsUniversality.GregoryFragment.FiniteTapeCodec.represent_every_countable_infinite_tape
