module

public import InvariantsAndUniversality.Universality.RootValency.RootFork
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {I : Type u} {V : I → Type u}

private theorem fork_vertex_valency_le (G : ∀ i, SimpleGraph (V i)) (P : I → Type u)
    (i : I) (x : PaddedFan (V i) (P i)) :
    valency (forkGraph G P) (some ⟨i,x⟩) ≤ Cardinal.mk (Option (PaddedFan (V i) (P i))) := by
  classical
  let g : (forkGraph G P).neighborSet (some ⟨i,x⟩) →
      Option (PaddedFan (V i) (P i)) := fun z => by
    rcases z with ⟨(_ | ⟨j,y⟩),h⟩
    · exact none
    · change ∃ e : i = j, (paddedFan (G j) (P j)).Adj
        ((congrArg (fun k => PaddedFan (V k) (P k)) e) ▸ x) y at h
      exact some (cast (congrArg (fun k => PaddedFan (V k) (P k)) (Classical.choose h).symm) y)
  have hg (z : (forkGraph G P).neighborSet (some ⟨i,x⟩)) :
      Option.map (Sigma.mk i) (g z) = z.1 := by
    rcases z with ⟨(_ | ⟨j,y⟩),h⟩
    · rfl
    · change ∃ e : i = j, (paddedFan (G j) (P j)).Adj
        ((congrArg (fun k => PaddedFan (V k) (P k)) e) ▸ x) y at h
      have e : i = j := Classical.choose h
      subst j
      rfl
  exact Cardinal.mk_le_of_injective (f := g) fun z z' h =>
    Subtype.ext ((hg z).symm.trans ((congrArg (Option.map (Sigma.mk i)) h).trans (hg z')))

theorem fork_vertex_valency (G : ∀ i, SimpleGraph (V i)) (P : I → Type u)
    (i : I) (x : PaddedFan (V i) (P i)) (hP : ℵ₀ ≤ Cardinal.mk (P i))
    (hV : Cardinal.mk (V i) ≤ Cardinal.mk (P i)) :
    valency (forkGraph G P) (some ⟨i,x⟩) = Cardinal.mk (P i) := by
  refine le_antisymm (fork_vertex_valency_le G P i x |>.trans ?_) ?_
  · have hOne : (1 : Cardinal.{u}) ≤ Cardinal.mk (P i) := by
      simpa using (Cardinal.natCast_lt_aleph0 (n := 1)).le.trans hP
    rw [Cardinal.mk_option, mk_paddedFan (P i) hP hV, Cardinal.add_eq_left hP hOne]
  · rw [← valency_paddedFan (G i) (P i) hP hV x]
    let f := intoFork G P i
    let g : (paddedFan (G i) (P i)).neighborSet x →
        (forkGraph G P).neighborSet (some ⟨i,x⟩) :=
      fun y => ⟨f y.1, (f.map_adj_iff).2 y.2⟩
    exact Cardinal.mk_le_of_injective (f := g) fun a b h =>
      Subtype.ext (f.injective (congrArg Subtype.val h))

theorem fork_cardinality [Nonempty I] (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ)
    (hP : ∀ i, ℵ₀ ≤ Cardinal.mk (P i))
    (hV : ∀ i, Cardinal.mk (V i) ≤ Cardinal.mk (P i))
    (hCof : (⨆ i, Cardinal.mk (P i)) = κ) :
    Cardinal.mk (RootFork V P) = κ := by
  have hsize : ∀ i, Cardinal.mk (PaddedFan (V i) (P i)) = Cardinal.mk (P i) :=
    fun i => mk_paddedFan (P i) (hP i) (hV i)
  refine le_antisymm ?_ ?_
  · have hsum : Cardinal.mk (Σ i, PaddedFan (V i) (P i)) ≤ κ := by
      rw [Cardinal.mk_sigma]
      calc
        Cardinal.sum (fun i => Cardinal.mk (PaddedFan (V i) (P i))) ≤
            Cardinal.mk I * (⨆ i, Cardinal.mk (PaddedFan (V i) (P i))) :=
          Cardinal.sum_le_mk_mul_iSup _
        _ ≤ κ * κ := by
          simp_rw [hsize, hCof]
          gcongr
        _ = κ := by rw [Cardinal.mul_eq_max hκ hκ, max_self]
    change Cardinal.mk (Option (Σ i, PaddedFan (V i) (P i))) ≤ κ
    rw [Cardinal.mk_option]
    calc
      _ ≤ κ + 1 := by gcongr
      _ = _ := Cardinal.add_eq_left hκ (by
        simpa using (Cardinal.natCast_lt_aleph0 (n := 1)).le.trans hκ)
  · rw [← hCof]
    refine ciSup_le ?_
    intro i
    rw [← hsize i]
    exact Cardinal.mk_le_of_injective (intoFork G P i).injective

theorem fork_connected (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) :
    (forkGraph G P).Connected := by
  apply (forkGraph G P).connected_iff_exists_forall_reachable.mpr
  refine ⟨none, ?_⟩
  rintro (_ | ⟨i, (_ | x)⟩)
  · exact ⟨.nil⟩
  · exact ⟨.cons (fork_adj_root_hub G P i) .nil⟩
  · have h : (forkGraph G P).Adj (hub V P i) (some ⟨i, some x⟩) := ⟨rfl,trivial⟩
    exact ⟨.cons (fork_adj_root_hub G P i) (.cons h .nil)⟩

#print axioms fork_vertex_valency
#print axioms fork_cardinality
#print axioms fork_connected

end IU.Root
