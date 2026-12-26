import KoebeWork.Straight
import KoebeWork.DiskCover

/-! Removing the marked face. The geometric union and disjointness
statements are for the given oriented incidences of this sphere. -/
namespace PlanarHost.PackingData
open SimpleGraph PlanarHost.PackingData.Sep
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a b c : V}

theorem markedDisk (P : PackingData G a b c) :
    ∃ (D : Drawing G) (r : V → ℝ),
      (∀ d t, D.γ d t = D.p d.fst + (t.val : ℂ) * (D.p d.snd - D.p d.fst)) ∧
      P.Balanced r ∧ r a = r b ∧ r b = r c ∧
      (∀ i j, G.Adj i j → sqDist (D.p i) (D.p j) = (r i + r j)^2) ∧
      (∀ i j, i ≠ j → ¬G.Adj i j → (r i + r j)^2 < sqDist (D.p i) (D.p j)) ∧
      let x := fun i => (D.p i).re
      let y := fun i => (D.p i).im
      Sep.Oriented P x y ∧
      {q | ∃ i j k, P.t i j k ∧ ¬ P.Outer i j k ∧ q ∈ triangle x y i j k} =
        triangle x y a c b ∧
      ∀ d e : G.Dart, ¬ P.Outer d.fst d.snd (P.third d) →
        ¬ P.Outer e.fst e.snd (P.third e) → P.face d ≠ P.face e →
        Disjoint (interior (triangle x y d.fst d.snd (P.third d)))
          (interior (triangle x y e.fst e.snd (P.third e))) := by
  obtain ⟨D,r,hs,hr,hab,hbc,ho,he,hn⟩ := P.straight
  exact ⟨D,r,hs,hr,hab,hbc,he,hn,ho,P.diskCover ho,P.disjointInteriors ho⟩

end PlanarHost.PackingData
