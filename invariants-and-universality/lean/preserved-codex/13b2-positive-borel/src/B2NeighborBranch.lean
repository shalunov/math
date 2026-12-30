import B2IssuerRootSchedule
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable (h : issuerNeighbors V L I J B D P T Z)
    (orig : OriginalTreeDiagram V L I J F)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)

include h orig fw tr lm in
theorem issuerNeighbors.branch (ι : Inclusion V N₀)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A) :
    ∃ π, Elementary V (V.app L V.empty) (V.app (V.app P V.empty) (V.app L V.empty)) π ∧
      V.sub π (V.app P V.empty) ∧
      ¬ CopyPositionRank N₀ (ι.j L) (ι.j I) (ι.j J) (ι.j π)
        (ι.j (V.app (V.app P V.empty) (V.app L V.empty))) ∧
      ∀ E, (∀ i, N₀.mem i N₀.omega → ∃ q, N₀.atPair E i q ∧ N₀.Map q N₀.omega (N₀.app (ι.j L) i)) →
        (∀ i a b, N₀.atPair E i a → N₀.atPair E i b → a = b) →
        (∀ i a, N₀.atPair E i a → N₀.mem i N₀.omega) →
        SameModelCopiedBranch N₀ (ι.j L) (ι.j I) (ι.j J) E (ι.j π)
          (ι.j (V.app (V.app P V.empty) (V.app L V.empty))) (ι.j U) := by
  obtain ⟨π,el,m,sch⟩ := h.schedule orig fw tr lm ι
  exact ⟨π,el,m,scheduled_branch orig fw tr lm bd (actual_inclusion_elementary ι el)
    h.first h.times h.lengths h.zero sch⟩


end IU13B2.Dyadic.InternalTree.Loom
