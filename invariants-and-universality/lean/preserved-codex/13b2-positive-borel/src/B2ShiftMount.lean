import B2FirstBookRank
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

/-- Same issuer, same moved legality graph and same label on a prescribed
    transitive stage. The first small source of this issuer is retained. -/
structure shiftMount (a : actualAlphabet V δ) (Q m κ μ N Z θ A ℓ R Y j F : V.obj)
    (b : localMove V δ a.H Z κ ℓ θ R Y j A) : Prop where
  source : V.mem κ A
  absent : ¬ V.atPair Q m (V.ordered μ N)
  present : V.atPair (V.app j Q) (V.app j m) (V.ordered μ N)
  late : V.mem μ ℓ
  shadow : V.mem μ (V.app b.f κ)
  code : V.mem (V.ordered μ N) (V.app a.H ℓ)
  old : ∃ e : localMove V δ a.H Z κ ℓ θ R Y j F, V.mem μ (V.app e.f κ) ∧
    ∃ π, Elementary V F (V.app j F) π ∧ V.sub π j ∧
      NominalOldStep a.emb F e.T e.f (a.emb.j (V.app j F)) (a.emb.j π)

theorem acceptedShift.mount (s : acceptedShift a₀ Q m κ μ N Z θ) :
    ∃ F ℓ R Y j, V.mem F (V.app a₀.H δ) ∧ V.mem κ ℓ ∧ V.mem ℓ δ ∧
      ∀ A, V.mem A (V.app a₀.H δ) → V.isTrans A → V.mem κ A →
        ∃ b : localMove V δ a₀.H Z κ ℓ θ R Y j A, shiftMount a₀ Q m κ μ N Z θ A ℓ R Y j F b := by
  obtain ⟨no,F,ℓ,R,Y,j,e,hi,code,wide,_,hit,rt⟩ := s
  have w := e.issuer
  refine ⟨F,ℓ,R,Y,j,w.ax,w.kell,w.ellδ,?_⟩
  intro A small tr k
  have y : NominalIssuer V δ a₀.H Z κ ℓ θ A R Y j :=
    ⟨w.h,w.v,w.kδ,w.ωκ,w.kell,w.ellδ,w.θo,w.δθ,w.r,w.ty,w.el,w.fixed,w.jump,
      w.inside,w.agree,small,_,k⟩
  obtain ⟨b⟩ := choose_local_move y tr
  exact ⟨b,k,no,hit,hi,(b.jumps k).2.1 _ hi,code,e,wide,rt⟩


end IU13B2.Dyadic.InternalTree.Loom
