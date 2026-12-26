import IUGameBasic
import LeanPool.AFormalizationOfBorelDeterminacyInLean.Proof.BorelDeterminacy

/-! Full-tree adapter for Manthe's Borel determinacy theorem.
The local API uses the length parity and the complete chronological history. -/
namespace IUA11.Game
open MeasureTheory Descriptive Tree GaleStewartGame
open scoped Stream'.Discrete Classical

private def full : Descriptive.tree ℕ := ⟨Set.univ, fun _ _ _ => Set.mem_univ _⟩
private def node (l : List ℕ) : full := ⟨l,Set.mem_univ _⟩

private def game (W : Set Play) : GaleStewartGame.Game ℕ where
  tree := full
  payoff := {z | z.val ∈ W}

private theorem history (z : Play) (n : ℕ) : Stream'.take n z = past z n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Stream'.take_succ' (s := z) n).trans ((congrArg (fun l => l ++ [z n]) ih).trans (past_succ z n).symm)

private noncomputable def tab {p : Player} (s : GaleStewartGame.Strategy full p) :
    List ℕ → ℕ := fun h => if hp : IsPosition h p then (s (node h) hp).val else 0

private theorem compat {p : Player} (s : GaleStewartGame.Strategy full p) (z : Play)
    (hz : follows p.toNat (tab s) z) : z ∈ Tree.body s.pre.subtree := by
  refine fun v hv => ⟨Set.mem_univ v,?_⟩
  intro y b h hb
  obtain ⟨hy,he⟩ := Stream'.Discrete.principalOpen_concat.mp
    (Stream'.Discrete.principalOpen_mono h hv)
  have hk := (Stream'.Discrete.principalOpen_iff_restrict _ _).mp hy
  have hk' := hk.trans (history z y.length)
  clear hk
  have hm := hz y.length hb
  rw [← hk',tab,dite_eq_left hb] at hm
  exact Set.mem_singleton_iff.mpr (Tree.ExtensionsAt.ext (he.symm.trans hm))

theorem determined (W : Set Play) (h : MeasurableSet W) : wins 0 W ∨ wins 1 W := by
  have hb : MeasurableSet[borel _] (game W).payoff := by
    let _ : MeasurableSpace (Tree.body full) := borel _
    let _ : BorelSpace (Tree.body full) := ⟨rfl⟩
    have hc : Continuous (fun z : Tree.body full => (fun n => z.val.get n : Play)) :=
      continuous_pi fun i => (continuous_apply i).comp continuous_subtype_val
    exact hc.measurable h
  obtain ⟨p,s,hs⟩ := GaleStewartGame.borel_determinacy (G := game W) hb
    (fun _ => ⟨⟨0, Set.mem_univ _⟩⟩)
  have win (z : Play) (hz : follows p.toNat (tab s) z) : z ∈ W ↔ p.toNat = 0 := by
    obtain ⟨u,hu,eq⟩ := hs (compat s z hz)
    cases p with
    | zero =>
      change u.val ∈ W at hu
      rw [eq] at hu
      exact iff_of_true hu rfl
    | one =>
      change u.val ∉ W at hu
      rw [eq] at hu
      exact iff_of_false hu one_ne_zero
  cases p
  · exact .inl ⟨tab s,win⟩
  · exact .inr ⟨tab s,win⟩

end IUA11.Game
