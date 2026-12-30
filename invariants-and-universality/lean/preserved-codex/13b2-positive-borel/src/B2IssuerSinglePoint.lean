import B2IssuerReadPoint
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

/-- On this source and short carrier the cut is fixed before the next
    mark, length, issuer, or arrow is proposed. -/
structure nextIssuerCut (a : issuedEdge V A T f) (p D χ : V.obj) : Prop where
  map : Elementary V T (V.app a.j A) p
  graph : displaced V T p D
  point : firstMovedOrdinal V D χ
  cover : ∀ x, V.mem x a.ℓ → V.mem x T ∧ V.app p x = x
  path : ∀ x, V.mem x A → V.app p (V.app f x) = V.app a.j x
  test : ∀ X q (b : issuedEdge V T X q), V.isTrans X → V.Map q T X → V.sub a.ℓ b.κ →
    V.mem b.κ T → (meetsNext a b ↔ V.app b.j T = V.app a.j A ∧ V.sub p b.j) ∧
      (meetsNext a b → b.κ = χ)

theorem issuedEdge.singlePoint (a : issuedEdge V A T f)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (cl : seedClosed V a.κ A) :
    ∃ p D χ, nextIssuerCut a p D χ := by
  obtain ⟨p,D,m,g,cv,sq,gate⟩ := a.displacedPoint ta tt fm cl
  obtain ⟨χ,c⟩ := readFirstMoved V D
  refine ⟨p,D,χ,m,g,c,cv,sq,?_⟩
  intro X q b tx qm sub k
  obtain ⟨e,w⟩ := gate X q b tx qm sub k
  refine ⟨e,?_⟩
  intro mt
  obtain ⟨v,le⟩ := w mt
  exact c.read (ord_mem b.issuer.h.1.1 b.issuer.kδ) v le


end IU13B2.Dyadic.InternalTree.Loom
