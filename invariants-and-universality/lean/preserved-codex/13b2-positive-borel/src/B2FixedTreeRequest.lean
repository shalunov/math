import B2FixedTreeGame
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

structure fixedRequest (V : ZFCModel.{0}) (L I J U F Q : V.obj) (params : List V.obj)
    (req : copyRequest V) (W : V.obj) : Prop where
  source : ∃ L' J' P A T f π R E, V.app L' V.empty = Q ∧
    chartTree V L' I J' (V.sUnion U) (V.power (V.sUnion F)) ∧
    fixedOver V L' I J' L J U F ∧ (∀ x ∈ params, V.mem x A) ∧
    chartCopy V L' I J' (V.sUnion U) (V.power (V.sUnion F)) P A T f π R ∧
    chartEnum V (V.app f L') T E ∧ chartRoster V L' I J' f E π R W ∧
    chartRequest req L' I J' f E π

def fixedIssue (V : ZFCModel.{0}) (L I J U W : V.obj) (req : copyRequest V) :=
  ((∃ σ, copyGameBranch V req.attempts req.edges σ) ∧
    OriginalGoodAttemptLimit V req.stages req.order req.root req.target) ∨
  ∃ Z θ μ α, fixedMeasure V (V.app L V.empty) req.attempts Z θ μ ∧
    fixedDrop V L I J U α ∧
    ∀ k b, V.mem k V.omega → StageArrow V J V.empty k b →
      V.mem (V.app W k) (V.app b req.attempts) ∧
      V.app α k = V.app (V.app b μ) (V.app W k)

theorem fixedFrame.game (d : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (m : V.mem η κ) (u : fixedMoves V L I J (V.app H η))
    (params : List V.obj) :
    ∃ req W, fixedRequest V L I J U F (V.app H η) params req W ∧
      req.target = V.app H η ∧ fixedIssue V L I J U W req := by
  obtain ⟨L',J',y,b,g,p⟩ := d.rankCut h v x a m u
  obtain ⟨P,A,T,f,π,R,E,W,s,c,l,r,_,_,req,t⟩ := g.prescribed b params
  exact ⟨req,W,⟨L',J',P,A,T,f,π,R,E,y,g,p,s,c,l,r,t⟩,
    t.2.2.2.2.2.1.trans y,p.game r c l b h v x t⟩

end IU13B2.Dyadic.InternalTree.Loom
