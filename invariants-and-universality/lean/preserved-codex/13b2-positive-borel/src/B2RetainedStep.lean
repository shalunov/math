import B2SupportHistory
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
variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

/-- For a particular retained arrow, comparison of the target
    and the transported root/support labels suffices. The old step,
    including its entire unary reading, is an output. -/
theorem issuedEdge.retainedStep (a : issuedEdge V (V.app L i) (V.app L j) f)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (lm : V.Map L V.omega U)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (sub : V.sub B V.omega) (root : N₀.Map π₀ (ι.j (V.app L V.empty)) Q₀)
    (ib : V.mem i B) (jb : V.mem j B) (ij : V.atPair I i j) (ff : StageArrow V J i j f)
    (pos : CopyPosition N₀ (ι.j L) (ι.j I) (ι.j J) π₀ Q₀ (ι.j i) s₀)
    (l : Elementary N₀ (ι.j a.Y) Y₁ c₁) (ty : N₀.isTrans Y₁)
    (q : N₀.app c₁ (ι.j (V.app a.j (V.app L i))) = Q₀)
    (supp : supportHistory ι L I J B i π₀ s₀ a c₁) :
    NominalOldStep ι (V.app L i) (V.app L j) f Q₀ s₀ := by
  have u := sub _ ib
  have v := sub _ jb
  have fm := (orig.admissible _ _ _ u v (.inr ij) ff).1
  obtain ⟨p,r,g,t,b,y,k,w⟩ := a.postCompose (orig.ranks _ u) (orig.ranks _ v) fm l ty
  rw [q] at y
  have st : TreeStep V I V.empty i := by
    have h := pos.2.1
    rw [← ι.zero] at h
    exact h.imp (ι.inj _ _) ((ι.graph _ _ _).mp)
  have hist := supp.complete orig sub ib st k
  have z := actual_aligned_history ι orig fw tr lm sub ib root pos g t ty y hist
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a.issuer,a.edge,_,_,p,r,g,t,ty,b,y,z,w⟩


end IU13B2.Dyadic.InternalTree.Loom
