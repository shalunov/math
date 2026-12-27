import Classes
import ClarksonBanachHost

/-!
# Banach spaces as additive topological groups

The received Banach space is linearly homeomorphic to an actual real submodule.
Continuous additive embeddings suffice, by density of the rational scalars.
-/

namespace FixedCardinal
open Cardinal Topology ClarksonHost
open InvariantsUniversality.FamilyLeftCompletion

universe u

structure Banach where
  X : Type u
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [complete : CompleteSpace X]

attribute [instance] Banach.group Banach.space Banach.complete

def Banach.Eligible (κ : Cardinal.{u}) (p : ℝ) (G : Banach.{u}) : Prop :=
  (∃ S : Set G.X, Dense S ∧ #↥S ≤ κ) ∧ RealClarkson p G.X

def Banach.Receives (H G : Banach.{u}) : Prop :=
  ∃ S : Submodule ℝ H.X, Nonempty (G.X ≃L[ℝ] S)

def Banach.T (G : Banach.{u}) : TGroup.{u} where
  X := Multiplicative G.X

theorem Banach.weight {κ : Cardinal.{u}} {p : ℝ} {G : Banach.{u}} (hκ : ℵ₀ ≤ κ)
    (h : Eligible κ p G) : allMetricClass κ G.T := by
  obtain ⟨⟨S, hd, hc⟩, _⟩ := h
  have hd' : DenseRange (Subtype.val : S → G.X) := by simpa using hd
  refine ⟨?_, (inferInstance : TopologicalSpace.MetrizableSpace G.X)⟩
  exact rationalBox_weight (oneMetricGauge_inducing.{u,u} G.X) hd' hκ le_rfl
    (Cardinal.mk_le_aleph0.trans hκ) hc

theorem Banach.receives_iff {H G : Banach.{u}} : H.Receives G ↔ H.T.Receives G.T := by
  constructor
  · rintro ⟨S, ⟨e⟩⟩
    let f : G.X →+ H.X := S.subtype.toAddMonoidHom.comp e.toLinearEquiv.toLinearMap.toAddMonoidHom
    change ∃ f : Multiplicative G.X →* Multiplicative H.X, IsEmbedding f
    refine ⟨AddMonoidHom.toMultiplicative f, ?_⟩
    have hs : IsEmbedding (Subtype.val : S → H.X) := IsEmbedding.subtypeVal
    exact hs.comp e.toHomeomorph.isEmbedding
  · rintro ⟨f, hf⟩
    let g : G.X →+ H.X := AddMonoidHom.toMultiplicative.symm f
    have hg : IsEmbedding g := hf
    let L : G.X →ₗ[ℝ] H.X :=
      { toFun := g, map_add' := map_add g, map_smul' := map_real_smul g hg.continuous }
    let e : G.X ≃ₗ[ℝ] L.range := LinearEquiv.ofInjective L hg.injective
    have he : IsEmbedding e := hg.codRestrict (LinearMap.range L : Set H.X)
      (fun x => ⟨x,rfl⟩)
    refine ⟨L.range, ⟨{ e with continuous_toFun := he.continuous, continuous_invFun := ?_ }⟩⟩
    apply he.isInducing.continuous_iff.mpr
    change Continuous (fun z => e (e.symm z))
    simpa only [Function.comp_def, LinearEquiv.apply_symm_apply] using
      (continuous_id' : Continuous (fun x : L.range => x))

def BanachUniversal (κ : Cardinal.{u}) (p : ℝ) : Prop :=
  ∃ H : Banach.{u}, Banach.Eligible κ p H ∧
    ∀ G : Banach.{u}, Banach.Eligible κ p G → H.Receives G

/-- Direct application of the already checked real Banach host. -/
theorem banach_universal {p : ℝ} (hp : 2 < p) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) : BanachUniversal κ p := by
  obtain ⟨X,n,m,c,d,h,hu⟩ := exists_real_banach_host hp hκ hpow
  let H : Banach := { X := X }
  refine ⟨H, ⟨d,h⟩, ?_⟩
  rintro G ⟨dG,hG⟩
  obtain ⟨f⟩ := hu G.X dG hG
  apply Banach.receives_iff.mpr
  change ∃ g : Multiplicative G.X →* Multiplicative X, IsEmbedding g
  exact ⟨AddMonoidHom.toMultiplicative f.toLinearMap.toAddMonoidHom, f.isometry.isEmbedding⟩

end FixedCardinal
