import RelayFiniteFactorCopyReadNative
import RelayEmbeddingFunctionSpaceNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

theorem elementary_literal_map_image {X Y j D A f : M.obj}
    (e : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (ax : M.mem A X) (fx : M.mem f X)
    (m : M.Map f D A) :
    M.Map (M.app j f) (M.app j D) (M.app j A) :=
  (mapInRank_iff ty (e.1.2 _ dx).1 (e.1.2 _ ax).1 (e.1.2 _ fx).1).mp
    ((e.transfer3 (mapInRank_adm M) dx ax fx).mp
      ((mapInRank_iff tx dx ax fx).mpr m))

/-- The finite support roster in the exact copy is the image of the
actual predecessor's one roster. The seed tuple is moved through the
issuing stage's map, independently of the representing function.
Neither roster equality nor typing is supplied per representative. -/
theorem finite_factor_copy_roster
    {X₀ X₁ Y₀ Y₁ p q G C ell A n z f : M.obj}
    (ep : Elementary M X₀ X₁ p) (eq : Elementary M Y₀ Y₁ q)
    (x₀ : M.isTrans X₀) (x₁ : M.isTrans X₁)
    (y₀ : M.isTrans Y₀) (y₁ : M.isTrans Y₁)
    (wx : M.mem M.omega X₀) (wy : M.mem M.omega Y₀)
    (gx : M.mem G X₀) (cx : M.mem C X₀) (ax : M.mem A X₀)
    (ly : M.mem ell Y₀) (fx : M.mem f X₀) (zy : M.mem z Y₀)
    (gm : M.Map G M.omega C) (nw : M.mem n M.omega)
    (fixp : M.app p n = n) (fixq : M.app q n = n)
    (zm : M.Map z n ell) (fm : M.Map f (M.app G n) A) :
    M.Map (M.app q z) n (M.app q ell) ∧
      M.Map (M.app p f) (M.app (M.app p G) n) (M.app p A) := by
  have nx := x₀ _ wx _ nw
  have ny := y₀ _ wy _ nw
  have dx := Emb.edge_mem x₀ gx (gm.2 _ nw).2
  have mz := elementary_literal_map_image eq y₀ y₁ ny ly zy zm
  have gp := elementary_literal_map_image ep x₀ x₁ wx cx gx gm
  have fp := elementary_literal_map_image ep x₀ x₁ dx ax fx fm
  have inc := (graphIn_iff x₀ gx nx dx).mpr (gm.2 _ nw).2
  have span := (ep.transfer3 (graphIn_adm M 0 1 2 (by decide) (by decide) (by decide)) gx nx dx).mp inc
  have row := (graphIn_iff x₁ (ep.1.2 _ gx).1 (ep.1.2 _ nx).1 (ep.1.2 _ dx).1).mp span
  have rp := map_at gp row
  rw [fixq] at mz
  rw [fixp] at rp
  rw [← rp] at fp
  exact ⟨mz,fp⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
