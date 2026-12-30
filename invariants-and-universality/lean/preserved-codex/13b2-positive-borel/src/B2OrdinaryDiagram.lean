import B2OrdinaryBound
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

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


def issuedEdges (V : ZFCModel.{0}) (L I J W G₁ : V.obj) :=
  ∀ k m j, V.mem k V.omega → V.mem m V.omega → chartPred V I k m →
    StageArrow V J k (V.succ m) j → ∃ C B N μ ℓ J' K ξ E,
    internalIssuer V L W G₁ k m j C B N μ ℓ J' K ξ E

structure scaleDiagram (V : ZFCModel.{0}) (L I J U F B : V.obj) : Prop where
  frame : fixedFrame V L I J U F
  contain : V.sub B (V.app L V.empty)
  data : ∃ χ H δ W G₁, uncountableHeight V χ ∧ levels V χ H ∧ V.app L V.empty = V.app H χ ∧
    boundedOmega V χ ∧ scaleClosure V χ ∧ Inaccessible V δ ∧ V.mem δ χ ∧
    risingStock V W ∧ Count V G₁ ∧ issuedEdges V L I J W G₁

theorem scaleDiagram.noDrop (d : scaleDiagram V L I J U F B) (α : V.obj) :
    ¬fixedDrop V L I J U α := by
  obtain ⟨_,_,_,_,_,h,v,x,b,c,a,y,r,g,e⟩ := d.data
  exact d.frame.noContinuousAtCard h v x b c a y r g e α

theorem scaleDiagram.request (d : scaleDiagram V L I J U F (V.app H κ))
    (h : regularRoom V κ H η) (params : List V.obj) :
    ∃ req W, frameRequest V L I J U F (V.app H η) params req W := by
  have t := h.rank.levelsOk.trans h.rank.ord (below_top h.lower)
  obtain ⟨L',u⟩ := d.frame.cut (d.contain _ (column_level h.rank.levelsOk h.lower)) t
  obtain ⟨J',diag,p,_⟩ := u.diagram
  have g : fixedFrame V L' I J' (V.sUnion U) (V.power (V.sUnion F)) :=
    ⟨u.domain,diag,d.frame.forward,d.frame.trans,d.frame.pred,d.frame.root⟩
  obtain ⟨P,A,T,f,π,R,E,W,s,c,l,r,_,_,req,a⟩ := g.unbounded
    (show chartBase V (V.app L' V.empty) by rw [u.start];exact h.target.2) params
  exact ⟨req,W,⟨L',J',P,A,T,f,π,R,E,u.start,g,p,s,c,l,r,a⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
