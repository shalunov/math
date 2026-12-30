import B2OwnUnpadPad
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


theorem inspection.prefix (r : inspection V κ H γ β B X Y K J U N Z F T π L A s t)
    (g : SharpEMDecoder V) (w : V.mem c g.C) :
    ∃ d m, V.mem d (s 0) ∧ V.mem m V.omega ∧
      ∀ i W C E S a b, V.mem i κ →
      relativeLast V (sharpMarkedDefBase V B) (shiftPoint V π L i) W →
      sharpEMTicketFrame V B W C E S → V.Map a V.omega W →
      V.mem b Y → V.Map b V.omega W → sharpAssignmentAgree V m a b →
      (V.atPair S c a ↔ roomAnswer V Y s (shiftPoint V π L i) d b) := by
  obtain ⟨d,m,e,u,t⟩ := sharp_actual_em_inner_compare_prefix r.new.grammar g w
  refine ⟨_,_,e,u,?_⟩
  intro i W C E S a b i₀ l cut f h k z
  obtain ⟨Q,q,p⟩ := r.new.frame_read (r.ordinal i₀) (r.point i₀).1 l (r.site i₀ l).2.1
  have eq : Q.C = s 0 := congrFun (q.params W) 2
  have y := (t W Q q.root eq _ _ _ cut).2 a b f ((q.full b).mpr ⟨h,k⟩) z
  have cd := r.new.domain.tr _ (r.new.domain.slots 0) _ e
  exact y.trans (p _ (r.new.pair cd h)).symm

end IU13B2.Dyadic.InternalTree.Loom
