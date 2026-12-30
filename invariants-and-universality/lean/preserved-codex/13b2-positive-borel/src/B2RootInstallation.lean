import B2MissedCofinal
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

variable (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (lm : V.Map L V.omega U)
    (sub : V.sub B V.omega) (zero : V.mem V.empty B)
    (a : issuedEdge V (V.app L V.empty) (V.app L i) f)
    (cl : seedClosed V a.κ (V.app L V.empty))
    (ib : V.mem i B) (step : V.atPair I V.empty i) (arrow : StageArrow V J V.empty i f)
    (len : V.app D i = a.ℓ)
    (base : V.app D V.empty = V.empty)

include orig tr fw lm sub zero cl ib step arrow len base in
theorem issuedEdge.install (ι : Inclusion V N₀) :
    ∃ π r, Elementary V (V.app L V.empty) (V.app a.j (V.app L V.empty)) π ∧ V.sub π a.j ∧
      CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) (ι.j π)
        (ι.j (V.app a.j (V.app L V.empty))) (ι.j V.empty) (ι.j π) ∧
      seesInterval ι (V.app L V.empty) (V.app D V.empty) (ι.j π) ∧
      scheduledIssuer ι L I J B D V.empty i f r (ι.j π) (ι.j (V.app a.j (V.app L V.empty))) a := by
  have nw := sub _ zero
  have iw := sub _ ib
  have fm := (orig.admissible _ _ _ nw iw (.inr step) arrow).1
  obtain ⟨π,_,g,t,_⟩ := actual_aligned_issuer (reflexiveInclusion V) a.issuer
    (orig.ranks _ nw) (orig.ranks _ iw) fm a.edge
  change Elementary V (V.app L V.empty) (V.app a.j (V.app L V.empty)) π at g
  change V.sub π a.j at t
  obtain ⟨r,rr⟩ := orig.arrow _ _ nw nw (.inl rfl)
  refine ⟨π,r,g,t,?_,?_,ib,step,arrow,a.containsCritical (orig.ranks _ nw) cl,
    by rw [len]; exact fun _ m => m,rfl,rr,?_,?_⟩
  · have e := actual_inclusion_elementary ι g
    rw [←lift_app ι lm nw,ι.zero] at e
    rw [ι.zero]
    exact actual_copy_start (actual_inclusion_original_tree ι orig lm tr) e
  · rw [base]
    exact fun _ m => (V.laws.empty_spec _ m).elim
  · intro x m
    rw [diagonal_arrow_fixed orig nw rr m,map_at a.issuer.el.1 (t _ (g.1.2 _ m).2)]
    exact (ι.graph _ _ _).mpr (g.1.2 _ m).2
  intro v _ ne lt
  exact (lt.elim ne (fun m => V.laws.empty_spec _ (fw _ _ m))).elim


end IU13B2.Dyadic.InternalTree.Loom
