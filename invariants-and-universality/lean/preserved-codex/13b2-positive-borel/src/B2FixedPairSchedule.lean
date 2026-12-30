import B2RootInstallation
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

def issuedEdge.onStages {A' T' : V.obj} (a : issuedEdge V A T f)
    (src : A = A') (dst : T = T') : issuedEdge V A' T' f := by
  subst A' T'
  exact a

/-- Fix the root and install the opening before the second arrow
    is known. The cut in the actual target is the criterion for every
    proposed following edge sharing this source, root and support. -/
theorem issuedEdge.fixedPair (a : issuedEdge V A T f)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (fw : ∀ i j, V.atPair I i j → V.mem i j)
    (lm : V.Map L V.omega U)
    (sub : V.sub B V.omega) (zero : V.mem V.empty B)
    (cl : seedClosed V a.κ A) (src : A = V.app L V.empty) (dst : T = V.app L i)
    (ib : V.mem i B) (step : V.atPair I V.empty i) (arrow : StageArrow V J V.empty i f)
    (len : V.app D i = a.ℓ)
    (base : V.app D V.empty = V.empty)
    (covers : ∀ v, V.mem v B → V.atPair I v i → TreeStep V I v V.empty)
    (cut : nextIssuerCut a p E χ) (ι : Inclusion V N₀) :
    ∃ π r, Elementary V A (V.app a.j A) π ∧ V.sub π a.j ∧
      scheduledIssuer ι L I J B D V.empty i f r (ι.j π) (ι.j (V.app a.j A)) (a.onStages src dst) ∧
      NominalOldStep ι A T f (ι.j (V.app a.j A)) (ι.j π) ∧
      ∀ X q j (b : issuedEdge V T X q) (last : X = V.app L j), V.mem j B → V.atPair I i j →
        StageArrow V J i j q → V.mem b.κ T → V.sub a.ℓ b.κ → V.sub (V.app D j) b.ℓ →
        ((∃ w, scheduledIssuer ι L I J B D i j q w (ι.j π) (ι.j (V.app a.j A))
          (b.onStages dst last)) ↔ V.app b.j T = V.app a.j A ∧ V.sub p b.j ∧ b.κ = χ) := by
  subst A T
  obtain ⟨π,r,el,t,pos,cv,h⟩ := a.install orig tr fw lm sub zero cl ib step arrow len base ι
  have root := lift_map ι el.1
  refine ⟨π,r,el,t,h,(h.next orig tr lm fw sub root zero pos cv).1,?_⟩
  intro X q j b last jb ij arr crit wide length
  subst X
  have inside := (orig.ranks _ (sub _ ib)) _ crit
  have jv := sub _ jb
  have m := (orig.admissible _ _ _ (sub _ ib) jv (.inr ij) arr).1
  have e := h.advance_iff orig tr fw sub zero cl covers len lm root pos cv
    b jb ij arr inside wide length
  obtain ⟨gate,point⟩ := cut.test _ _ b (orig.ranks _ jv) m wide crit
  exact e.trans ⟨fun a => ⟨(gate.mp a).1,(gate.mp a).2,point a⟩,fun q => gate.mpr ⟨q.1,q.2.1⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
