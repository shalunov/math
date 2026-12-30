import B2EarlierContract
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


def earlierIssued (V : ZFCModel.{0}) (Q k ℓ : V.obj) :=
  ∃ T i I K Z R E F W q, subtreeCarrier V Q T i k ℓ I K Z R E F W q

theorem earlierContract.full (l : earlierContract V Q k ℓ B f T i)
    (u : innerEmbedding V A B f) (g : innerGround V A)
    (w : V.mem V.omega k) (b : V.Ordinal k) (d : V.mem k Q) : Elementary V Q T i := by
  have v := l.2.2.1
  have s := l.2.2.2.1
  have p := l.2.2.2.2.1
  have m := pair_domain u.map l.1
  have wk := b.1 _ w
  have _: V.mem k A := u.tx _ m.1 _ d
  have j x (b : V.mem x k) : V.app f x = x :=
    map_at u.map (s _ _ (p _ b))
  have x := g.lists
  obtain ⟨i',e,a⟩ := u.restrict g.rules g.tables x.omega x.internalFinite
    (u.finite x (j _ w)) (fun n t => j _ (wk _ t)) m.1
  rw [map_at u.map l.1] at e
  have y := V.map_ext e.1 v (fun x h => (a _ h).trans (map_at u.map (s _ _ (v.2 _ h).2)))
  exact y ▸ e

theorem earlierAttempt.finish (u : earlierAttempt V X V.omega Q k ℓ P)
    (o : V.mem V.omega k) (b : V.Ordinal k)
    (h : innerGround V A) (t : chartLists V Q)
    (p : ∀ B f, V.atPair P B f → innerEmbedding V A B f) :
    earlierIssued V Q k ℓ := by
  obtain ⟨B,f,r,T,_,i,_,s,I,_,K,_,Z,_,R,_,E,_,F,_,W,_,q,_,stock,cls,sp⟩ := u
  have v := stock.read t
  have a := s.full (p _ _ r) h o b v.crit
  obtain ⟨d,m,_,l⟩ := s.2.2.2.2.2
  exact ⟨T,i,I,K,Z,R,E,F,W,q,v,cls,t.trans,s.2.1,a,(subtreeRead.iff a.1).mp sp,
    fun _ w => map_at a.1 (s.2.2.2.2.1 _ w),by rwa [map_at a.1 m]⟩

end IU13B2.Dyadic.InternalTree.Loom
