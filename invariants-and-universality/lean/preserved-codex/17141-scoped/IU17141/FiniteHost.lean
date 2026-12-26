import IU17141.Address
import IU17141.Packing
import IU17141.Sphere
import IU17141.Compact
import IU17141.Conversion
import Mathlib.Basic.Finite.Sum

/-! From the finite packing theorem to a uniform ordinary host for the whole
countable class. The bound and the distinguished address are fixed before
choosing a guest, a finite subgraph or a root. -/

namespace PlanarHost
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- One or two vertices can be packed directly using unit disks. -/
private theorem tinyPack [Finite V] (h : Nat.card V ≤ 2) :
    ∃ x : V → ℝ, ∀ i j, i ≠ j → (x i - x j)^2 = 4 := by
  let := Fintype.ofFinite V
  have hcard : Fintype.card V ≤ Fintype.card (Fin 2) := by
    rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => if e i = 0 then 0 else 2, ?_⟩
  intro i j hij
  have he : e i ≠ e j := e.injective.ne hij
  have cases : (e i = 0 ∧ e j ≠ 0) ∨ (e i ≠ 0 ∧ e j = 0) := by
    have hz : (0 : Fin 2).val = 0 := rfl
    omega
  rcases cases with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> norm_num [hi, hj]

/-- For every connected finite planar guest, all original vertices of the
triangulation are interior, so both directions of each radius comparison
hold uniformly. -/
theorem finitePacking (koebe : Koebe.{u})
    [Finite V] {Δ : ℕ} (hp : Planar G) (hg : Bounded G Δ) (hc : G.Connected) :
    ∃ x y R : V → ℝ, (∀ i, 0 < R i) ∧
      (∀ i j, i ≠ j → (R i + R j)^2 ≤ (x i - x j)^2 + (y i - y j)^2) ∧
      (∀ i j, G.Adj i j → (x i - x j)^2 + (y i - y j)^2 = (R i + R j)^2) ∧
      ∀ i j, G.Adj i j → R i ≤ ringConstant (max (3*Δ) 6) * R j := by
  by_cases h : 3 ≤ Nat.card V
  · obtain ⟨F, hF⟩ := hp G ⟨Function.Embedding.refl _, fun _ _ h => h⟩ hc h
    let : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
    obtain ⟨x, y, R, pos, sep, tan, ratio⟩ :=
      packSphere koebe (sphereExtension F hc hF) (triangulateBound F hg)
    refine ⟨fun i => x (.inl i), fun i => y (.inl i), fun i => R (.inl i),
      fun i => pos _, ?_, ?_, ?_⟩
    · intro i j hij
      exact sep _ _ (fun e => hij (Sum.inl.inj e))
    · intro i j hij
      exact tan _ _ ((triangulateAdj F i j).mpr hij)
    · intro i j hij
      exact ratio _ _ (by simp) (by simp) (by simp) ((triangulateAdj F i j).mpr hij)
  · obtain ⟨x, hx⟩ := tinyPack (V := V) (by omega)
    refine ⟨x, fun _ => 0, fun _ => 1, fun _ => zero_lt_one, ?_, ?_, ?_⟩
    · intro i j hij
      norm_num [hx i j hij]
    · intro i j hij
      norm_num [hx i j hij.ne]
    · intro i j _
      rw [mul_one]
      exact one_le_ringConstant _

/-- The same host works for all countable planar guests with degree bound Δ,
including disconnected graphs with infinitely many components. -/
theorem ordinaryHost (koebe : Koebe.{u})
    (Δ : ℕ) :
    ∃ (H : SimpleGraph (ℕ × Address)) (D : ℕ), Bounded H D ∧ IsOrdinaryHost.{u,0} H Δ := by
  obtain ⟨H, D, o, hh, locate⟩ :=
    addressHost.{u} (ringConstant (max (3*Δ) 6)) (one_le_ringConstant _)
  refine ⟨copies H, D, copiesBound hh, ?_⟩
  intro X _ K hp hg
  refine compactHost hg hh o ?_
  intro s _ hc z
  obtain ⟨x, y, R, pos, sep, tan, ratio⟩ :=
    finitePacking koebe (hp.induce s) (hg.induce s) hc
  exact locate _ z x y R pos sep tan ratio

end PlanarHost
