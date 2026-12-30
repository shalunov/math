import B2PaddedRestriction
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


theorem localMove.innerTest (r : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V σ U) (h : Inaccessible V σ) (e : A = V.app U σ)
    (k : V.mem κ σ) (z : Inaccessible V ℓ)
    (b : V.mem B A) (m₀ : V.mem m A) (t : V.mem x (V.app W ℓ)) :
    V.atPair (V.app r.f B) (V.app r.f m) x ↔ V.atPair (V.app j B) (V.app j m) x := by
  obtain ⟨π,d⟩ := r.raw
  obtain ⟨xt,fix⟩ := r.inaccessibleSupport v h e k z d _ t
  have y := r.issuer.el.map_trans r.issuer.ty (issuer_below r.issuer _ r.issuer.ax) r.before
  have g := (innerEmbedding.ofFull d.el r.after y).read (relativeTicket.atPair V 0 1 2)
    (push (V.app r.f B) (push (V.app r.f m) (V.env x))) (by
      rintro (_|_|_)
      · exact (r.step.1.2 _ b).1
      · exact (r.step.1.2 _ m₀).1
      exact xt)
  change V.atPair (V.app r.f B) (V.app r.f m) x ↔
    V.atPair (V.app π (V.app r.f B)) (V.app π (V.app r.f m)) (V.app π x) at g
  rwa [d.square _ b,d.square _ m₀,fix] at g

theorem localMove.hitRank (r : localMove V δ W H κ ℓ θ R Y j A)
    (k : V.mem κ χ) (s : V.mem χ δ) : V.sub (V.app W ℓ) (V.app j (V.app W χ)) := by
  have a := r.issuer
  have u : NominalIssuer V δ W H κ ℓ θ (V.app W χ) R Y j :=
    ⟨a.h,a.v,a.kδ,a.ωκ,a.kell,a.ellδ,a.θo,a.δθ,a.r,a.ty,a.el,a.fixed,a.jump,
      a.inside,a.agree,column_level a.v s,_,a.v.ordinals a.h.1.1 (below_top s) _ k⟩
  exact u.reaches rfl k s

end IU13B2.Dyadic.InternalTree.Loom
