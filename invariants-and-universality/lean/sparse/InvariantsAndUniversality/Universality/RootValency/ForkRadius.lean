module

public import InvariantsAndUniversality.Universality.RootValency.ForkBounds
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {I : Type u} {V : I → Type u}

theorem fork_root_eccent_le_two (G : ∀ i, SimpleGraph (V i)) (P : I → Type u) :
    (forkGraph G P).eccent none ≤ 2 := by
  apply ((forkGraph G P).eccent_le_iff none 2).mpr
  rintro (_ | ⟨i,(_ | x)⟩)
  · simp
  · let p : (forkGraph G P).Walk none (hub V P i) :=
      .cons (fork_adj_root_hub G P i) .nil
    exact p.edist_le.trans (by simp [p, SimpleGraph.Walk.length])
  · have h : (forkGraph G P).Adj (hub V P i) (some ⟨i, some x⟩) := ⟨rfl,trivial⟩
    let p : (forkGraph G P).Walk none (some ⟨i, some x⟩) :=
      .cons (fork_adj_root_hub G P i) (.cons h .nil)
    exact p.edist_le.trans (by simp [p, SimpleGraph.Walk.length])

private theorem enat_two_le_of_one_lt (e : ℕ∞) (he : 1 < e) : 2 ≤ e :=
  (show ∀ z : ℕ∞, 1 < z → 2 ≤ z from by
    refine fun z => ENat.recTopCoe (fun _ => le_top) (fun n h => ?_) z
    have hn : (1 : ℕ) < n := ENat.natCast_lt_natCast.mp (by simpa using h)
    simpa using ENat.natCast_le_natCast.mpr (show (2 : ℕ) ≤ n from hn)) e he

theorem fork_radius_two [Nontrivial I] (G : ∀ i, SimpleGraph (V i)) (P : I → Type u)
    (hp : ∀ i, Nonempty (P i)) : (forkGraph G P).radius = 2 := by
  classical
  let K := forkGraph G P
  refine le_antisymm (K.radius_le_eccent (u := none) |>.trans
    (fork_root_eccent_le_two G P)) ?_
  obtain ⟨v,hv⟩ := K.exists_eccent_eq_radius
  rw [← hv]
  apply enat_two_le_of_one_lt
  apply lt_of_not_ge
  intro h
  have hall := (K.eccent_le_one_iff v).mp h
  rcases v with (_ | ⟨i,x⟩)
  · let i : I := Classical.ofNonempty
    let p : P i := (hp i).some
    let z : RootFork V P := some ⟨i,some (.inr (p,false))⟩
    have hz : (none : RootFork V P) ≠ z := by
      dsimp [z]
      intro he
      cases he
    have hadj : K.Adj none z := hall z hz
    change some ((.inr (p,false)) : Padded (V i) (P i)) = none at hadj
    cases hadj
  · obtain ⟨j,hij⟩ := exists_ne i
    have hz : (some ⟨i,x⟩ : RootFork V P) ≠ hub V P j := by
      intro he
      have he' : some i = some j := congrArg (Option.map Sigma.fst) he
      exact hij (Option.some.inj he').symm
    have hadj : K.Adj (some ⟨i,x⟩) (hub V P j) := hall _ hz
    obtain ⟨he,_⟩ := hadj
    exact hij he.symm

variable {X Y : Type u}

theorem edist_map_le {G : SimpleGraph X} {H : SimpleGraph Y} (f : G →g H) (x y : X) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  by_cases h : G.Reachable x y
  · obtain ⟨w, hw⟩ := h.exists_walk_length_eq_edist
    simpa only [SimpleGraph.Walk.length_map, hw] using (w.map f).edist_le
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    exact le_top

theorem iso_edist {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ≃g H) (x y : X) :
    H.edist (f x) (f y) = G.edist x y := by
  refine le_antisymm (edist_map_le f.toHom x y) ?_
  simpa using edist_map_le f.symm.toHom (f x) (f y)

theorem iso_eccent {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ≃g H) (x : X) :
    H.eccent (f x) = G.eccent x := by
  unfold SimpleGraph.eccent
  rw [← f.surjective.iSup_comp (H.edist (f x))]
  exact iSup_congr (iso_edist f x)

theorem iso_radius {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ≃g H) :
    H.radius = G.radius := by
  unfold SimpleGraph.radius
  rw [← f.surjective.iInf_comp H.eccent]
  exact iInf_congr (iso_eccent f)

#print axioms fork_radius_two
#print axioms iso_radius

end IU.Root
