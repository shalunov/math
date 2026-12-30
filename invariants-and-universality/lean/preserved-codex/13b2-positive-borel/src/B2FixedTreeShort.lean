import B2FixedTreeCarrier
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

theorem fixedReps.edge (c : fixedReps a₁ Q G₁ W₁)
    (m : V.Map f Q (V.app a₁.f Q)) (d : ∀ x, V.mem x Q → V.app f x = V.app a₁.f x) :
    ∃ q, NominalShortEdge V κ ℓ Q j a₁.I a₁.K a₁.Z a₁.V₀ a₁.E₁ a₁.E₂
      G₁ W₁ q (V.app a₁.f Q) f := by
  obtain ⟨q,b,o,r⟩ := c.quotient
  have a := a₁.edge
  refine ⟨q,a.labels,a.tuples,a.sourcePairs,a.targetPairs,a.table,a.read₁,a.table₂,
    a.read₂,c.graphs,c.reps,b,o,?_,?_⟩
  · intro x y u v
    rw [r _ u,r _ v]
    exact a.membership _ _ (c.sub _ u) (c.sub _ v)
  intro x y p
  have u := (pair_domain m p).1
  obtain ⟨s,g,i,e,w,t⟩ := c.diagonal u
  refine ⟨_,_,i,e,?_⟩
  rw [← map_at m p,d _ u,← t,← r _ w]
  exact (b.2 _ w).2

theorem localMove.onCut (a : localMove V δ W H κ ℓ θ R Y j A)
    (w : V.mem Q A) (u : ∃ x, V.mem x Q)
    (m : V.Map f Q (V.app a.f Q)) (d : ∀ x, V.mem x Q → V.app f x = V.app a.f x) :
    ∃ b : issuedEdge V Q (V.app a.f Q) f, b.κ = κ ∧ b.ℓ = ℓ ∧ b.I = a.I ∧
      b.j = j ∧ b.K = a.K ∧ b.E₁ = a.E₁ ∧ b.E₂ = a.E₂ := by
  obtain ⟨G',W',g,p⟩ := actual_short_representatives (V:=V) (κ:=a.K) (A:=Q)
    (E₁:=a.E₁) (Λ:=a.I)
  have c : fixedReps a Q G' W' := ⟨g,p,w⟩
  obtain ⟨q,h⟩ := c.edge m d
  have e := a.issuer
  have y : NominalIssuer V δ W H κ ℓ θ Q R Y j :=
    ⟨e.h,e.v,e.kδ,e.ωκ,e.kell,e.ellδ,e.θo,e.δθ,e.r,e.ty,e.el,e.fixed,e.jump,
      e.inside,e.agree,e.v.trans e.h.1.1 (at_top _ _) _ e.ax _ w,u⟩
  exact ⟨⟨δ,W,H,κ,ℓ,θ,R,Y,j,a.I,a.K,a.Z,a.V₀,a.E₁,a.E₂,G',W',q,y,h⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
