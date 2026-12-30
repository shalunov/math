import B2RosterCopyGather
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


variable {C C' : V.obj}

theorem supportedGraph.internal (h : supportedGraph V X D j y u C B)
    (e₀ : rebase V Y Y' e A) (c : chartSmall V (V.app e B))
    (d : Count V D) (td : V.isTrans D) (w : ∃ x, V.mem x D)
    (ct : V.isTrans C) (cc : Count V C)
    (ta : V.isTrans A) (sa : chartSmall V A)
    (bx : V.mem B Y) (ux : V.mem u Y) (um : V.Map u C' Y)
    (j₀ : Elementary V X T j)
    (v : levels V η U) (h₀ : Inaccessible V η) (z : X = V.app U η)
    (ty : V.isTrans T) (bt : V.mem B T) (m : V.Map y D T) : V.mem y T := by
  obtain ⟨f,s,g,t,p,q,a,b⟩ := h.pickRows um
  have u₀ := sa.contains td d
  have fa := sa.map d u₀.1 t (sa.contains ct cc).1
  have sb := e₀.paste c d u₀.2 ta td bx ux (e₀.source _ e₀.low _ fa) t um p a
  exact supportedGraph.combine j₀ v h₀ z ty d td w m q p (ty _ bt _ sb) b

end IU13B2.Dyadic.InternalTree.Loom
