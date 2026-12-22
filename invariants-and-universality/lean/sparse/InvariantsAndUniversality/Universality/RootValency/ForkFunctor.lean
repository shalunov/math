module

public import InvariantsAndUniversality.Universality.RootValency.ForkBounds
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {I V W : Type u}

def paddedMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (P : Type u) :
    paddedGraph G P ↪g paddedGraph H P where
  toFun := Sum.map f id
  inj' := Sum.map_injective.mpr ⟨f.injective, Function.injective_id⟩
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact f.map_adj_iff
    · simp [paddedGraph, paddedAdj]
    · simp [paddedGraph, paddedAdj]
    · simp [paddedGraph, paddedAdj]

def coneMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    coneGraph G ↪g coneGraph H where
  toFun := Option.map f
  inj' := Option.map_injective f.injective
  map_rel_iff' := by
    rintro (_ | x) (_ | y)
    · rfl
    · rfl
    · rfl
    · exact f.map_adj_iff

def fanMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (P : Type u) :
    paddedFan G P ↪g paddedFan H P :=
  coneMap (paddedMap f P)

variable {A B P : I → Type u}
variable {G : ∀ i, SimpleGraph (A i)} {H : ∀ i, SimpleGraph (B i)}

def mapSigmaFan (f : ∀ i, G i ↪g H i) :
    (Σ i, PaddedFan (A i) (P i)) → (Σ i, PaddedFan (B i) (P i)) :=
  fun a => ⟨a.1, fanMap (f a.1) (P a.1) a.2⟩

theorem mapSigmaFan_injective (f : ∀ i, G i ↪g H i) :
    Function.Injective (mapSigmaFan (P := P) f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hi : i = j := congrArg Sigma.fst h
  subst j
  have he : fanMap (f i) (P i) x = fanMap (f i) (P i) y := by
    change (⟨i, fanMap (f i) (P i) x⟩ : Σ k, PaddedFan (B k) (P k)) =
      ⟨i, fanMap (f i) (P i) y⟩ at h
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and, eq_self] using h
  exact congrArg (Sigma.mk i) ((fanMap (f i) (P i)).injective he)

/-- Extend one whole tuple of induced embeddings through a common root. -/
def forkMap (f : ∀ i, G i ↪g H i) :
    forkGraph G P ↪g forkGraph H P where
  toFun := Option.map (mapSigmaFan (P := P) f)
  inj' := Option.map_injective (mapSigmaFan_injective (P := P) f)
  map_rel_iff' := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩)
    · rfl
    · cases y <;> simp [forkGraph, forkAdj, mapSigmaFan, fanMap, coneMap] <;> first | rfl | (intro h; cases h)
    · cases x <;> simp [forkGraph, forkAdj, mapSigmaFan, fanMap, coneMap] <;> first | rfl | (intro h; cases h)
    · change (forkGraph H P).Adj (some ⟨i,fanMap (f i) (P i) x⟩)
        (some ⟨j,fanMap (f j) (P j) y⟩) ↔
        (forkGraph G P).Adj (some ⟨i,x⟩) (some ⟨j,y⟩)
      by_cases he : i = j
      · subst j
        exact (intoFork H P i).map_adj_iff.trans ((fanMap (f i) (P i)).map_adj_iff.trans
          (intoFork G P i).map_adj_iff.symm)
      · constructor
        · intro h
          exact False.elim (he (Exists.choose h))
        · intro h
          exact False.elim (he (Exists.choose h))

theorem forkMap_preservesValency (f : ∀ i, G i ↪g H i)
    (hP : ∀ i, ℵ₀ ≤ Cardinal.mk (P i))
    (hA : ∀ i, Cardinal.mk (A i) ≤ Cardinal.mk (P i))
    (hB : ∀ i, Cardinal.mk (B i) ≤ Cardinal.mk (P i)) :
    PreservesValency (forkGraph G P) (forkGraph H P) (forkMap f) := by
  rintro (_ | ⟨i,x⟩)
  · change valency (forkGraph G P) none = valency (forkGraph H P) none
    rw [fork_root_valency, fork_root_valency]
  · change valency (forkGraph G P) (some ⟨i,x⟩) =
      valency (forkGraph H P) (some ⟨i,fanMap (f i) (P i) x⟩)
    rw [fork_vertex_valency G P i x (hP i) (hA i),
      fork_vertex_valency H P i _ (hP i) (hB i)]

#print axioms forkMap_preservesValency

end IU.Root
