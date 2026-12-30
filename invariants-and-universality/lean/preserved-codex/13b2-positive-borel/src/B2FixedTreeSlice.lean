import B2FixedTreeRequest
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

structure fixedSlice (a : localMove V δ W H κ ℓ θ R Y j A)
    (b : localMove V δ W H κ ℓ θ R Y j Q) : Prop where
  inside : V.mem Q A
  target : b.T = V.app a.f Q
  acts : ∀ x, V.mem x Q → V.app b.f x = V.app a.f x
  labels : b.I = a.I
  alphabet : b.K = a.K
  unary : b.E₁ = a.E₁
  binary : b.E₂ = a.E₂
  quotient : ∀ x, V.mem x b.W₀ → V.mem x a.W₀ ∧ V.app b.q x = V.app a.q x

theorem localMove.slice (a : localMove V δ W H κ ℓ θ R Y j A)
    (w : V.mem Q A) (tq : V.isTrans Q) (u : ∃ x, V.mem x Q) :
    ∃ b : localMove V δ W H κ ℓ θ R Y j Q, fixedSlice a b := by
  obtain ⟨f,m,d⟩ := fixedRestrict a.step a.before a.after w
  obtain ⟨G',W',g,p⟩ := actual_short_representatives (V:=V) (κ:=a.K) (A:=Q)
    (E₁:=a.E₁) (Λ:=a.I)
  have c : fixedReps a Q G' W' := ⟨g,p,w⟩
  obtain ⟨q,b,o,r⟩ := c.quotient
  have e := a.issuer
  have y : NominalIssuer V δ W H κ ℓ θ Q R Y j :=
    ⟨e.h,e.v,e.kδ,e.ωκ,e.kell,e.ellδ,e.θo,e.δθ,e.r,e.ty,e.el,e.fixed,e.jump,
      e.inside,e.agree,e.v.trans e.h.1.1 (at_top _ _) _ e.ax _ w,u⟩
  have h : NominalShortEdge V κ ℓ Q j a.I a.K a.Z a.V₀ a.E₁ a.E₂ G' W' q (V.app a.f Q) f := by
    refine ⟨a.edge.labels,a.edge.tuples,a.edge.sourcePairs,a.edge.targetPairs,a.edge.table,
      a.edge.read₁,a.edge.table₂,a.edge.read₂,c.graphs,c.reps,b,o,?_,?_⟩
    · intro x z i v
      rw [r _ i,r _ v]
      exact a.edge.membership _ _ (c.sub _ i) (c.sub _ v)
    intro x z v
    have i := (pair_domain m.1 v).1
    obtain ⟨s,g,t,l,p',e'⟩ := c.diagonal i
    refine ⟨_,_,t,l,?_⟩
    rw [← map_at m.1 v,d _ i,← e',← r _ p']
    exact (b.2 _ p').2
  let e₁ : issuedEdge V Q (V.app a.f Q) f :=
    ⟨δ,W,H,κ,ℓ,θ,R,Y,j,a.I,a.K,a.Z,a.V₀,a.E₁,a.E₂,G',W',q,y,h⟩
  exact ⟨e₁.asMove tq (a.step.map_trans a.after w tq) m,w,rfl,d,rfl,rfl,rfl,rfl,
    fun x v => ⟨c.sub x v,r x v⟩⟩

theorem shiftMount.slice {a : localMove V δ a₀.H Z κ ℓ θ R Y j A}
    (u : shiftMount a₀ Q m κ μ N Z θ A ℓ R Y j F a)
    (w : V.mem D A) (t : V.isTrans D) (kd : V.mem κ D) :
    ∃ b : localMove V δ a₀.H Z κ ℓ θ R Y j D,
      fixedSlice a b ∧ shiftMount a₀ Q m κ μ N Z θ D ℓ R Y j F b := by
  obtain ⟨b,g⟩ := a.slice w t ⟨_,kd⟩
  exact ⟨b,g,kd,u.absent,u.present,u.late,by rw [g.acts _ kd]; exact u.shadow,u.code,u.old⟩

end IU13B2.Dyadic.InternalTree.Loom
