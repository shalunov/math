module
public import CurveLiftGeometry

@[expose] public section

namespace EAC.CurveLift

/-- Among three distinct additive coordinates of the lift, at least two are
coordinates of the original variety. Dominance restricts to those two. -/
theorem additive_bound {n : ℕ} {V : Set (Point n)} {f : (Coord n → ℂ) → ℂ}
    (h : ¬ AtLeast V Prod.fst 2) : ¬ AtLeast (variety V f) Prod.fst 3 := by
  classical
  rintro ⟨u, hu⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, ∀ i : Fin 2, u (a.succAbove i) ≠ 0 := by
    by_cases hz : ∃ a, u a = 0
    · obtain ⟨a, ha⟩ := hz
      exact ⟨a, fun i hi => Fin.succAbove_ne a i (u.injective (hi.trans ha.symm))⟩
    · exact ⟨0, fun i hi => hz ⟨_, hi⟩⟩
  let s : Fin 2 → Fin n := fun i => (u (a.succAbove i)).pred (ha i)
  have hs (i : Fin 2) : (s i).succ = u (a.succAbove i) := Fin.succ_pred _ _
  have hj : Function.Injective a.succAbove := Fin.succAbove_right_injective
  apply h
  refine ⟨⟨s, fun i j hij => hj (u.injective ?_)⟩, ?_⟩
  · exact (hs i).symm.trans ((congrArg Fin.succ hij).trans (hs j))
  intro g hg hz v
  let select := fun (t : Vec 3) (i : Fin 2) => t (a.succAbove i)
  have H := hu _ (hg.comp select (fun _ => Poly.x _)) (fun p hp => by
    have he : select (fun j => p.1 (u j)) = (fun i => (base p).1 (s i)) :=
      funext fun i => congrArg p.1 (hs i).symm
    change g (select (fun j => p.1 (u j))) = 0
    rw [he]
    exact hz (base p) hp.1)
  let t := Function.extend a.succAbove v (fun _ => 0)
  have ht : select t = v := funext fun i => hj.extend_apply _ _ _
  exact ht ▸ H t

end EAC.CurveLift
end
