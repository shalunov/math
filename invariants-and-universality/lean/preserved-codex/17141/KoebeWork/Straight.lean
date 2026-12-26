import KoebeWork.Boundary
import KoebeWork.Noncrossing

/-! Extra information about the actual development used in the packing
proof. All original segments form a drawing. The distinguished centers
have equal radii. All unmarked faces have the positive orientation. -/
namespace PlanarHost.PackingData
open SimpleGraph
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a b c : V}

/-- For each *given* face system, one straight noncrossing drawing realizes
its orientations, with the marked face on the outside. -/
theorem straight (P : PackingData G a b c) :
    ∃ (D : Drawing G) (r : V → ℝ),
      (∀ d t, D.γ d t = D.p d.fst + (t.val : ℂ) * (D.p d.snd - D.p d.fst)) ∧
      P.Balanced r ∧ r a = r b ∧ r b = r c ∧
      Sep.Oriented P (fun i => (D.p i).re) (fun i => (D.p i).im) ∧
      (∀ i j, G.Adj i j → sqDist (D.p i) (D.p j) = (r i + r j)^2) ∧
      ∀ i j, i ≠ j → ¬G.Adj i j → (r i + r j)^2 < sqDist (D.p i) (D.p j) := by
  obtain ⟨r,hr⟩ := P.solveRadii
  obtain ⟨s,hs⟩ := P.frame hr
  obtain ⟨z,hz⟩ := hs.develop hr.1
  have ho := hs.orientation hr.1 hz
  have he (i j : V) (h : G.Adj i j) : sqDist (z i) (z j) = (r i+r j)^2 := by
    rw [add_comm (r i) (r j)]
    exact length_sq hr.1 hz j i h.symm
  have hn (i j : V) (h : i ≠ j) (h' : ¬G.Adj i j) :
      (r i + r j)^2 < sqDist (z i) (z j) :=
    P.separation _ _ r hr.1 he ho h h'
  have hsep (i j : V) (h : i ≠ j) : (r i + r j)^2 ≤ sqDist (z i) (z j) := by
    by_cases hij : G.Adj i j
    · exact (he i j hij).ge
    exact (hn i j h hij).le
  let A : DiskSegments G := ⟨z,r,hr.1,hsep,he⟩
  exact ⟨A.drawing,r,fun _ _ => rfl,hr,(hs.outer_equal hr.1).1,(hs.outer_equal hr.1).2,ho,he,hn⟩

end PlanarHost.PackingData
