import EmbeddingReadout1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}

/-- Any cylinder inclusion forces reverse inclusion of finite graphs.
At an unassigned bit one can change the canonical point at just this bit. -/
theorem reflects {p q : Cube.Condition.{u}} (sub : Cube.image q ≤ Cube.image p) : q ≤ p := by
  classical
  rintro ⟨i,b⟩ h
  have all (x : Cube.Position.{u} → Bool) (hx : x ∈ Cohen.carrier (Cube.image q)) :
      x (Cube.position i) = b := (Cube.mem_image p x).mp (sub hx) i b h
  by_cases k : ∃ c, (i,c) ∈ q.graph
  · obtain ⟨c,hc⟩ := k
    have eq := ((Cube.mem_image q _).mp (Cube.point_mem q) i c hc).symm.trans
      (all _ (Cube.point_mem q))
    exact eq ▸ hc
  · let x := Function.update (Cube.point q) (Cube.position i) (!b)
    have hx : x ∈ Cohen.carrier (Cube.image q) := by
      apply (Cube.mem_image _ _).mpr
      intro j c hc
      have diff : Cube.position j ≠ Cube.position i := fun e =>
        k ⟨c,Cube.position.injective e ▸ hc⟩
      unfold x
      rw [Function.update_of_ne diff]
      exact (Cube.mem_image _ _).mp (Cube.point_mem q) j c hc
    have bad := all x hx
    simp only [x,Function.update_self] at bad
    cases b <;> contradiction

theorem cube_iff (p q : Cube.Condition.{u}) : Cube.image q ≤ Cube.image p ↔ q ≤ p :=
  ⟨reflects,fun h => Cube.mono h⟩

end IU1796.OrdinaryGroups
