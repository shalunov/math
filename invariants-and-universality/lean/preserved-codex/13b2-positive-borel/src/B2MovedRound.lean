import B2UpperReply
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

/-- One actual shifted round. The two legal width comparisons are
    made against different images. The old reply relation rejects
    this same letter before the shift, as it must. -/
theorem descentBook.movedRound
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (rc : freshRecord G a₀ d c X τ W A₀ f n u v β κ N)
    (nw : V.mem n V.omega) (mf : V.Map f n ξ)
    (y : V.mem β (V.succ j)) (a : V.mem τ β)
    (o : V.Ordinal θ) (t : V.mem δ θ) :
    ∃ μ N' T U D Z' Z F ℓ R Y j', ∃ m : localMove V δ a₀.H Z κ ℓ θ R Y j' F,
      V.mem κ μ ∧ V.mem μ ℓ ∧ V.mem μ (V.app m.f κ) ∧ V.mem μ (V.app j' κ) ∧
      V.atPair L (V.ordered f (V.ordered μ N')) β ∧
      playRow V G.C A₀ (V.app W τ) β (plusThree V β) U D T ∧
      replyReads G a₀.H δ (V.ordered X f) μ β U D N' ∧
      lawfulWidth V V.omega δ Z' μ ∧ chosenStretch G a₀ d (V.ordered X f) U D Z' μ ∧
      (∀ x, ¬ V.atPair Q (V.ordered κ x) (V.ordered μ N')) ∧
      ∃ π, Elementary V F (V.app j' F) π ∧ V.sub π j' ∧
        NominalOldStep a₀.emb F m.T m.f (a₀.emb.j (V.app j' F)) (a₀.emb.j π) := by
  obtain ⟨μ,N',T,U,D,H',Z',k,r,u₁,_,w,_,_,law,stretch⟩ :=
    h.aboveReply p₀ l d₀ nw mf y a rc.upperWidth.1
  obtain ⟨_,Z,F,_,ℓ,R,Y,j',m,_,_,_,a₁,a₂,a₃,_⟩ := rc.issuedAbove k law.1 o t
  obtain ⟨π,e,s,g⟩ := m.root
  refine ⟨μ,N',T,U,D,Z',Z,F,ℓ,R,Y,j',m,k,a₁,a₂,a₃,r,u₁,w,law,stretch,?_,π,e,s,(g a₀.emb).1⟩
  intro x q
  obtain ⟨_,_,m₁,m₂,d₁⟩ := h.rule.1 _ q
  obtain ⟨rfl,rfl⟩ := ordered_inj d₁
  obtain ⟨⟨_,_,_,_,g₁,g₂,b₂⟩,_⟩ := (h.rule.2 _ _ m₁ m₂).mp q
  obtain ⟨rfl,rfl⟩ := ordered_inj g₁
  obtain ⟨rfl,rfl⟩ := ordered_inj g₂
  exact not_self ((ord_mem l.1.1.1 law.1).1 _ k _ b₂)


end IU13B2.Dyadic.InternalTree.Loom
