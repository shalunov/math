import B2DistantLater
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


def singleRow (V : ZFCModel.{0}) (g x y : V.obj) :=
  V.atPair g x y ∧ ∀ k z, V.atPair g k z → k = x → z = y

theorem singleRow.ticket (V : ZFCModel.{0}) (g x y : Nat) :
    relativeTicket V (fun _ s => singleRow V (s g) (s x) (s y)) := by
  unfold singleRow
  repeat' first | apply relativeTicket.both | apply relativeTicket.atPair |
    apply relativeTicket.eachEdge | apply relativeTicket.imp | apply relativeTicket.eq

theorem subtreeCarrier.point
    (a : subtreeCarrier V X T i κ ℓ I K Z P E F W q)
    (u : V.sub I (V.app i K)) (k : V.mem K X) (h : V.mem y T) :
    ∃ g s, V.mem g X ∧ V.mem s I ∧ singleRow V (V.app i g) s y := by
  rcases a.span _ h with ⟨x,z,rfl⟩|⟨g,s,gx,t,_,hit,one⟩
  · obtain ⟨s,b,g,m,gg,l,_⟩ := a.classes.diagonal _ _ (a.arrow.1.2 _ z).2
    have d : relativeTicket V (fun _ r => ∀ s, V.mem s (r 1) → singleRow V (r 0) s (r 2)) := by
      apply relativeTicket.inside
      apply singleRow.ticket
    have r : ∀ s, V.mem s (V.app i K) → singleRow V (V.app i g) s (V.app i x) :=
      ((innerEmbedding.ofFull a.arrow a.trans a.target).read d (push g (push K (V.env x)))
        (by rintro (_|_|n); exact m; exact k; exact z)).mp (by
          intro s j
          refine ⟨l _ j,?_⟩
          rintro _ _ b rfl
          exact (map_at gg b).symm.trans (map_at gg (l _ j)))
    exact ⟨_,_,m,b,r _ (u _ b)⟩
  refine ⟨_,_,gx,t,hit,?_⟩
  rintro _ _ w rfl
  exact one _ w

end IU13B2.Dyadic.InternalTree.Loom
