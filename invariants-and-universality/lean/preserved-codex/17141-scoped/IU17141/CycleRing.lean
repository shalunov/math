import IU17141.Faces
import IU17141.Ring

/-! A cyclic order of touching petals implies both connectivity hypotheses
used by the Ring Lemma. Extra tangencies do not affect the argument. -/

namespace PlanarHost
open SimpleGraph

universe u
variable {I : Type u} {T : SimpleGraph I} {n : ℕ}

/-- A cyclic listing of all neighbors with consecutive contacts. -/
def ContactCycle (T : SimpleGraph I) : Prop :=
  ∃ (m : ℕ) (e : Fin m ≃ I), ∀ i, T.Adj (e i) (e (faceSucc i))

namespace ContactCycle

private theorem segment (e : Fin n ≃ I) (h : ∀ i, T.Adj (e i) (e (faceSucc i)))
    {s : Set I} (i j : Fin n) (hi : e i ∈ s) (hj : e j ∈ s) (hle : i ≤ j)
    (inside : ∀ t : Fin n, i ≤ t → t ≤ j → e t ∈ s) :
    (T.induce s).Reachable ⟨e i, hi⟩ ⟨e j, hj⟩ := by
  cases n
  · exact Fin.elim0 i
  rename_i n
  induction j using Fin.induction with
  | zero =>
    have hix : i = 0 := le_antisymm hle (Fin.zero_le i)
    subst i
    exact .rfl
  | succ j ih =>
    by_cases hij : i = j.succ
    · subst i
      exact .rfl
    have hlt : i < j.succ := lt_of_le_of_ne hle hij
    have hij' : i ≤ j.castSucc := Nat.le_of_lt_succ hlt
    have hcs : j.castSucc ≤ j.succ := Nat.le_succ j.val
    have hx := inside j.castSucc hij' hcs
    have hx' := ih hx hij' (fun t h₁ h₂ => inside t h₁ (h₂.trans hcs))
    have hx'' : (T.induce s).Adj ⟨e j.castSucc, hx⟩ ⟨e j.succ, hj⟩ := by
      change T.Adj (e j.castSucc) (e j.succ)
      have he : faceSucc j.castSucc = j.succ := by
        unfold faceSucc
        rw [dite_eq_left (show j.castSucc.val + 1 < n+1 from Nat.succ_lt_succ j.isLt)]
        rfl
      exact he ▸ h j.castSucc
    exact hx'.trans hx''.reachable

theorem preconnected (hc : ContactCycle T) : T.Preconnected := by
  obtain ⟨m, e, h⟩ := hc
  intro a b
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  have all (i j : Fin m) (hij : i ≤ j) : T.Reachable (e i) (e j) :=
    (segment e h (s := Set.univ) i j trivial trivial hij (fun _ _ _ => trivial)).map
      ((Embedding.induce (G := T) Set.univ).toHom)
  rcases le_total i j with hij | hij
  · exact all i j hij
  · exact (all j i hij).symm

theorem remove (hc : ContactCycle T) (z : I) : (T.induce {z}ᶜ).Preconnected := by
  obtain ⟨m, e, h⟩ := hc
  obtain ⟨k, rfl⟩ := e.surjective z
  let s : Set I := {e k}ᶜ
  have mem (t : Fin m) : e t ∈ s ↔ t ≠ k := not_congr e.injective.eq_iff
  have fwd (i j : Fin m) (hi : e i ∈ s) (hj : e j ∈ s) (hle : i ≤ j) :
      (T.induce s).Reachable ⟨e i, hi⟩ ⟨e j, hj⟩ := by
    have hi' := (mem i).mp hi
    have hj' := (mem j).mp hj
    by_cases hs : j < k ∨ k < i
    · exact segment e h i j hi hj hle fun t h₁ h₂ => (mem t).mpr (by omega)
    let lo : Fin m := ⟨0, by omega⟩
    let up : Fin m := ⟨m - 1, by omega⟩
    have hl : lo ≤ i := Nat.zero_le _
    have hu : j ≤ up := Nat.le_sub_one_of_lt j.isLt
    have hl' := (mem lo).mpr (by omega)
    have hu' := (mem up).mpr (by omega)
    have left := segment e h lo i hl' hi hl fun t h₁ h₂ => (mem t).mpr (by omega)
    have right := segment e h j up hj hu' hu fun t h₁ h₂ => (mem t).mpr (by omega)
    have wrap : (T.induce s).Adj ⟨e up, hu'⟩ ⟨e lo, hl'⟩ := by
      have he : faceSucc up = lo := by
        rw [faceSucc, dite_eq_right (show ¬up.val + 1 < m by unfold up; dsimp; omega)]
      change T.Adj (e up) (e lo)
      exact he ▸ h up
    exact left.symm.trans (wrap.symm.reachable.trans right.symm)
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  rcases le_total i j with hij | hij
  · exact fwd i j ha hb hij
  · exact (fwd j i hb ha hij).symm

end ContactCycle
end PlanarHost
