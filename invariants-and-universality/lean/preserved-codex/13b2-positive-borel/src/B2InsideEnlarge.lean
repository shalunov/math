import B2InsideComparison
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


theorem localMove.enlarge (a : localMove V δ W H κ ℓ θ R Y j Q)
    (u : V.mem Q A) (l : V.mem A (V.app W δ)) (t : V.isTrans A) :
    ∃ b : localMove V δ W H κ ℓ θ R Y j A, fixedSlice b a := by
  have h := a.issuer
  have y : NominalIssuer V δ W H κ ℓ θ A R Y j :=
    ⟨h.h,h.v,h.kδ,h.ωκ,h.kell,h.ellδ,h.θo,h.δθ,h.r,h.ty,h.el,h.fixed,h.jump,h.inside,h.agree,l,_,u⟩
  obtain ⟨b⟩ := choose_local_move y t
  obtain ⟨d,z⟩ := b.slice u a.before h.a0
  obtain ⟨f,g,r⟩ := a.uniqueness d
  obtain ⟨i,k,o,p⟩ := b.sameExtender a
  refine ⟨b,u,f.trans z.target,fun x m => by rw [g,z.acts _ m],i,k,o,p,?_⟩
  intro x m
  rw [r]
  apply z.quotient
  obtain ⟨s,v,w,q,_,m₁,m₂,m₃,m₄,rfl⟩ := (a.edge.reps _).mp m
  rw [i,← z.labels] at m₁
  rw [k,← z.alphabet] at m₂
  rw [o,← z.unary] at m₃
  exact (d.edge.reps _).mpr ⟨_,_,_,_,(d.edge.partials _).mpr ⟨_,m₂⟩,m₁,m₂,m₃,m₄,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
