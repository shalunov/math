module

public import InvariantsAndUniversality.Universality.RootValency.PaddedFan
public import InvariantsAndUniversality.Universality.RootValency.RootContext

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {I : Type u} {V : I → Type u}

/-- The outer root is `none`, and the inner `none` in each coordinate is its hub. -/
abbrev RootFork (V P : I → Type u) :=
  Option (Σ i : I, PaddedFan (V i) (P i))

def forkAdj (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) :
    RootFork V P → RootFork V P → Prop
  | none, none => False
  | none, some a => a.2 = none
  | some a, none => a.2 = none
  | some a, some b =>
      ∃ e : a.1 = b.1, (paddedFan (G b.1) (P b.1)).Adj ((congrArg
        (fun i => PaddedFan (V i) (P i)) e) ▸ a.2) b.2

/-- Attach independent padded fan pieces at one root. -/
def forkGraph (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) :
    SimpleGraph (RootFork V P) where
  Adj := forkAdj G P
  symm.symm := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) h
    · exact h
    · exact h
    · exact h
    · change ∃ e : i = j, (paddedFan (G j) (P j)).Adj
        ((congrArg (fun k => PaddedFan (V k) (P k)) e) ▸ x) y at h
      obtain ⟨e,h⟩ := h
      subst j
      exact ⟨rfl, h.symm⟩
  loopless.irrefl := by
    rintro (_ | ⟨i,x⟩) h
    · exact h
    · change ∃ e : i = i, (paddedFan (G i) (P i)).Adj
        ((congrArg (fun k => PaddedFan (V k) (P k)) e) ▸ x) x at h
      obtain ⟨e,h⟩ := h
      have hh : (paddedFan (G i) (P i)).Adj x x := h
      exact (paddedFan (G i) (P i)).loopless.irrefl x hh

def intoFork (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) (i : I) :
    paddedFan (G i) (P i) ↪g forkGraph G P where
  toFun x := some ⟨i,x⟩
  inj' := by
    intro x y h
    have hh := Option.some.inj h
    cases hh
    rfl
  map_rel_iff' := by
    intro x y
    change (∃ e : i = i, (paddedFan (G i) (P i)).Adj
        ((congrArg (fun k => PaddedFan (V k) (P k)) e) ▸ x) y) ↔
      (paddedFan (G i) (P i)).Adj x y
    constructor
    · rintro ⟨_,h⟩
      exact h
    · exact fun h => ⟨rfl,h⟩

def hub (V P : I → Type u) (i : I) : RootFork V P := some ⟨i, none⟩

def intoForkOriginal (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) (i : I) :
    G i ↪g forkGraph G P :=
  (intoFork G P i).comp (intoPaddedFan (G i) (P i))

/-- The only neighbors of the top root are the specified branch hubs. -/
def rootNeighborEquiv (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) :
    (forkGraph G P).neighborSet none ≃ I where
  toFun z := by
    rcases z with ⟨(_ | ⟨i,x⟩),h⟩
    · exact False.elim h
    · exact i
  invFun i := ⟨hub V P i, rfl⟩
  left_inv := by
    rintro ⟨(_ | ⟨i,x⟩),h⟩
    · exact False.elim h
    · have hx : x = none := h
      subst x
      rfl
  right_inv := by intro i; rfl

theorem fork_root_valency (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) :
    valency (forkGraph G P) none = Cardinal.mk I :=
  Cardinal.mk_congr (rootNeighborEquiv G P)

/-- The branch port data needed by the arbitrary-host read-out really is present. -/
theorem fork_adj_root_hub (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) (i : I) :
    (forkGraph G P).Adj none (hub V P i) := rfl

theorem fork_adj_hub_original (G : ∀ i, SimpleGraph (V i)) (P : I → Type u)
    (i : I) (x : V i) :
    (forkGraph G P).Adj (hub V P i) (intoForkOriginal G P i x) := by
  exact ⟨rfl,trivial⟩

theorem fork_original_not_root (G : ∀ i, SimpleGraph (V i)) (P : I → Type u)
    (i : I) (x : V i) : intoForkOriginal G P i x ≠ none := by
  intro h
  change (some ⟨i, some (.inl x)⟩ : RootFork V P) = none at h
  cases h

#print axioms intoFork
#print axioms fork_root_valency
#print axioms fork_adj_hub_original

end IU.Root
