import B2IssuerLengths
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
theorem issuerNeighbors.schedule (ι : Inclusion V N₀) :
    ∃ π, Elementary V (V.app L V.empty) (V.app (V.app P V.empty) (V.app L V.empty)) π ∧
      V.sub π (V.app P V.empty) ∧
      ∀ i, V.mem i B → ∃ j f r, ∃ a : issuedEdge V (V.app L i) (V.app L j) f,
        scheduledIssuer ι L I J B D i j f r (ι.j π) (ι.j (V.app (V.app P V.empty) (V.app L V.empty))) a := by
  obtain ⟨k,u,b,p⟩ := h.next _ h.first
  have fm := (orig.admissible _ _ _ V.laws.infinity.1.1 (h.times _ p.toStage)
    (.inr p.advances) p.short).1
  obtain ⟨π,_,g,t,_⟩ := actual_aligned_issuer (reflexiveInclusion V) b.issuer
    (orig.ranks _ V.laws.infinity.1.1) (orig.ranks _ (h.times _ p.toStage)) fm b.edge
  change Elementary V (V.app L V.empty) (V.app b.j (V.app L V.empty)) π at g
  change V.sub π b.j at t
  refine ⟨π,by rw [p.label]; exact g,by rw [p.label]; exact t,?_⟩
  intro i ib
  have ri := h.reach fw tr ib
  obtain ⟨r,gr⟩ := orig.arrow _ _ V.laws.infinity.1.1 (h.times _ ib) ri
  obtain ⟨j,f,a,w⟩ := h.next _ ib
  refine ⟨j,f,r,a,w.toStage,w.advances,w.short,w.critical,by rw [w.length]; exact fun _ q => q,
    congrArg ι.j (by rw [← w.label]; exact h.sameTarget fw lm ib),gr,?_,?_⟩
  · intro x m
    have e := h.commutes orig fw h.first ib ri gr m
    rw [w.label,p.label] at e
    have px := (g.1.2 _ m).2
    rw [e,map_at b.issuer.el.1 (t _ px)]
    exact (ι.graph _ _ _).mpr px
  intro v vb nz vi
  obtain ⟨i',f',z,c,cl,_⟩ := h.pred _ vb nz
  obtain ⟨g',fg⟩ := orig.arrow _ _ (h.times _ vb) (h.times _ ib) vi
  have sub : V.sub z.ℓ (V.app D i) := c.length ▸ h.increasing fw vb ib vi
  refine ⟨i',f',g',z,⟨c.fromStage,c.advances,c.short,fg,cl,fun _ l => w.left _ (sub _ l),?_⟩,sub⟩
  rw [← c.length]
  exact h.support orig fw vb ib vi fg


end IU13B2.Dyadic.InternalTree.Loom
