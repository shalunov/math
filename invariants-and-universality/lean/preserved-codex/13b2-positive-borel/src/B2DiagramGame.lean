import B2DiagramDrop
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


/-- The construction uses only elementary squares over one hull.
    In particular it works for the two different source carriers of
    a nonlinear move and does not require ambient sequence closure. -/
structure frameRequest (V : ZFCModel.{0}) (L I J U F Q : V.obj) (params : List V.obj)
    (req : copyRequest V) (W : V.obj) : Prop where
  source : ∃ L' J' P A T f π R E, V.app L' V.empty = Q ∧
    fixedFrame V L' I J' (V.sUnion U) (V.power (V.sUnion F)) ∧
    fixedOver V L' I J' L J U F ∧ (∀ x ∈ params, V.mem x A) ∧
    frameCopy V L' I J' (V.sUnion U) (V.power (V.sUnion F)) P A T f π R ∧
    chartEnum V (V.app f L') T E ∧ chartRoster V L' I J' f E π R W ∧
    chartRequest req L' I J' f E π

theorem fixedFrame.frameGame (d : fixedFrame V L I J U F)
    (h : Inaccessible V κ) (v : IU13B1.Large.levels V κ H) (x : V.app L V.empty = V.app H κ)
    (a : Inaccessible V η) (m : V.mem η κ)
    (params : List V.obj) :
    ∃ req W, frameRequest V L I J U F (V.app H η) params req W ∧
      req.target = V.app H η ∧ fixedIssue V L I J U W req := by
  obtain ⟨R,o⟩ := v.restrict h.1.1 m
  have eq := v.agree o h.1.1 (below_top m) (at_top _ _)
  have i : V.mem (V.app H η) (V.app L V.empty) := by
    rw [x]
    exact (v.2 _ (at_top _ _) _).mpr ⟨_,m,fun _ y => y⟩
  obtain ⟨L',u⟩ := d.cut i (v.trans h.1.1 (below_top m))
  obtain ⟨J',diag,p,_⟩ := u.diagram
  have g : fixedFrame V L' I J' (V.sUnion U) (V.power (V.sUnion F)) :=
    ⟨u.domain,diag,d.forward,d.trans,d.pred,d.root⟩
  have y := u.start
  have b : chartBase V (V.app L' V.empty) := (y.trans eq).symm ▸ chartBase.rank a o
  obtain ⟨P,A,T,f,π,R,E,W,s,c,l,r,_,_,req,t⟩ := g.unbounded b params
  exact ⟨req,W,⟨L',J',P,A,T,f,π,R,E,y,g,p,s,c,l,r,t⟩,
    t.2.2.2.2.2.1.trans y,p.frameGame r c l b h v x t⟩


end IU13B2.Dyadic.InternalTree.Loom
