import KoebeWork.Exact

/-! Removing a forest of the dual graph preserves primal connectivity. -/
namespace PlanarHost.PackingData
open SimpleGraph
universe u

theorem primal_complement {V : Type u} {G : SimpleGraph V} {a b c : V}
    (P : PackingData G a b c) {T : Finset G.edgeSet} (hT : Trees.Forest P.face T)
    (Q : V → Prop) (h : ∀ d : G.Dart, Trees.key d ∉ T → (Q d.fst ↔ Q d.snd)) :
    ∀ x y, Q x ↔ Q y := by
  let cut (d : G.Dart) := ¬ (Q d.fst ↔ Q d.snd)
  have flip (d : G.Dart) : cut d ↔ cut d.symm := not_congr iff_comm
  have supp (d : G.Dart) (hd : cut d) : Trees.key d ∈ T := by
    by_contra hn
    exact hd (h d hn)
  have along (d : G.Dart) : Q d.fst ↔ Q d.snd := by
    by_contra hd
    obtain ⟨e,he,leaf⟩ := hT cut flip supp ⟨d,hd⟩
    have h₁ : Q (P.rot e).fst ↔ Q (P.rot e).snd := by
      by_contra hbad
      exact P.rot_ne e (leaf _ hbad (P.face_rot _))
    have h₂ : Q (P.rot (P.rot e)).fst ↔ Q (P.rot (P.rot e)).snd := by
      by_contra hbad
      exact P.rot_two_ne e (leaf _ hbad (by simp))
    rw [P.rot_two_snd] at h₂
    exact he (h₁.trans h₂).symm
  intro x y
  have reach := (reachable_iff_reflTransGen _ _).mp (P.connected x y)
  induction reach with
  | refl => rfl
  | tail _ hxy ih => exact ih.trans (along ⟨(_, _), hxy⟩)

end PlanarHost.PackingData
