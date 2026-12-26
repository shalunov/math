import IU17141.Plane
import IU17141.CycleRing

/-! The only geometric input in this file is the finite circle packing theorem
for a sphere triangulation, with its specified outer face. All radius estimates
are derived from the packing. -/

namespace PlanarHost
open SimpleGraph

universe u

/-- Finite Koebe theorem in the triangulated-disk form. Distinct disks have
disjoint interiors and touch exactly along edges. At each interior vertex,
the neighbors are cyclically ordered with consecutive contacts and surround
its center (the closed half-plane formulation). No degree or scale bound
enters the statement. -/
def Koebe : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {a b c : V}, Sphere G a b c →
    ∃ x y R : V → ℝ,
      (∀ i, 0 < R i) ∧
      (∀ i j, i ≠ j → (R i + R j)^2 ≤ (x i - x j)^2 + (y i - y j)^2) ∧
      (∀ i j, G.Adj i j ↔ (x i - x j)^2 + (y i - y j)^2 = (R i + R j)^2) ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ c →
        ContactCycle (G.induce (G.neighborSet i)) ∧
          ∀ u v : ℝ, ∃ j : G.neighborSet i, u * (x j - x i) + v * (y j - y i) ≤ 0

theorem packSphere (koebe : Koebe.{u}) {V : Type u} [Finite V] {G : SimpleGraph V}
    {a b c : V} {d : ℕ} (s : Sphere G a b c) (hb : Bounded G d) :
    ∃ x y R : V → ℝ, (∀ i, 0 < R i) ∧
      (∀ i j, i ≠ j → (R i + R j)^2 ≤ (x i - x j)^2 + (y i - y j)^2) ∧
      (∀ i j, G.Adj i j → (x i - x j)^2 + (y i - y j)^2 = (R i + R j)^2) ∧
      ∀ i j, i ≠ a → i ≠ b → i ≠ c → G.Adj i j → R i ≤ ringConstant d * R j := by
  obtain ⟨x, y, R, hpos, hsep, ht, hint⟩ := koebe s
  refine ⟨x, y, R, hpos, hsep, fun i j => (ht i j).mp, ?_⟩
  intro i j ha hb' hc hij
  obtain ⟨cycle, surround⟩ := hint i ha hb' hc
  have ring : CompleteRing (G.induce (G.neighborSet i))
      (fun k => x k) (fun k => y k) (fun k => R k) (x i) (y i) (R i) := by
    refine ⟨hpos i, fun k => hpos k, ?_, ?_, ?_, surround, cycle.preconnected, cycle.remove⟩
    · intro k
      rw [add_comm]
      exact ((ht k i).mp (G.adj_symm k.property)).symm
    · intro k l h
      exact hsep k l (fun e => h (Subtype.ext e))
    · intro k l h
      exact ((ht k l).mp h).symm
  have card : Nat.card (G.neighborSet i) ≤ d := by
    obtain ⟨S, hS, hD⟩ := hb i
    have hEq : G.neighborSet i = (S : Set V) := Set.ext fun k => (hS k).symm
    rw [hEq]
    simpa using hD
  exact ring.bound card ⟨j, hij⟩

end PlanarHost
