import B2RowBoundCut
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


variable {D₀ : returnData V}

theorem returnData.edge.fixedColumn
    (a : D₀.edge X (V.app H η) μ w B i L q)
    (v : levels V δ H) (o : V.Ordinal δ) (b : V.mem η δ)
    (m : V.mem μ η) (h : Inaccessible V μ) :
    ∀ x, V.mem x (V.app H μ) → V.app i x = x := by
  obtain ⟨H₁,t⟩ := v.restrict o b
  have e := v.agree t o (below_top b) (at_top _ _)
  have el : IU13B1.Large.Elementary V (V.app H₁ η) D₀.B D₀.f := e ▸ a.2.arrow
  have u := rankPointFixed t (ord_mem o b) h m el a.2.target a.2.fixes
  intro x z
  rw [← a.2.restriction _ (v.mono o (below_top b) m _ z)]
  apply u
  rwa [← v.agree t o (below_top b) (below_top m)]

theorem returnData.edge.traceColumn
    (a : D₀.edge X (V.app H η) μ w B i L q)
    (v : levels V δ H) (o : V.Ordinal δ) (b : V.mem η δ)
    (m : V.mem μ η) (h : Inaccessible V μ) (x₀ : V.mem (V.app H η) X)
    (p₀ : V.mem P X) (s : V.mem x (V.app H μ)) :
    V.mem x (V.app i P) ↔ V.mem x P := by
  have u := a.1.trans _ x₀ _ (v.mono o (below_top b) m _ s)
  have y := a.1.arrow.mem_iff u p₀
  rw [a.fixedColumn v o b m h _ s] at y
  exact y

end IU13B2.Dyadic.InternalTree.Loom
