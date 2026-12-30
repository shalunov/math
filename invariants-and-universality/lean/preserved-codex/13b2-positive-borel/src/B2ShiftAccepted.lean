import B2ShiftEdge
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

/-- The long image gives actual shifted graph membership. The short
    arrow has the same required jump. The unshifted answer is illegal. -/
def acceptedShift (a : actualAlphabet V δ) (Q m κ μ N Z θ : V.obj) :=
  ¬ V.atPair Q m (V.ordered μ N) ∧
  ∃ F ℓ R Y j, ∃ e : localMove V δ a.H Z κ ℓ θ R Y j F,
    V.mem μ ℓ ∧ V.mem (V.ordered μ N) (V.app a.H ℓ) ∧ V.mem μ (V.app e.f κ) ∧
    V.mem μ (V.app j κ) ∧ V.atPair (V.app j Q) (V.app j m) (V.ordered μ N) ∧
    ∃ π, Elementary V F (V.app j F) π ∧ V.sub π j ∧
      NominalOldStep a.emb F e.T e.f (a.emb.j (V.app j F)) (a.emb.j π)

theorem descentBook.accept
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (s : shiftReady G a₀ X τ W A f α κ N P Z)
    (k : V.mem κ μ) (md : V.mem μ δ)
    (y : moveTag V m κ p n v N) (a : V.atPair K (V.ordered f m) α)
    (b : shiftBank a₀ f β L P) (u : V.atPair L (V.ordered f (V.ordered μ Y)) β)
    (o : V.Ordinal θ) (t : V.mem δ θ)
    (d₀ : ∀ ν x, V.mem ν κ → V.atPair P ν x → V.atPair Q m (V.ordered ν x)) :
    acceptedShift a₀ Q m κ μ Y Z θ := by
  have r := (b.2 _).mpr u
  obtain ⟨F,ℓ,R,Y',j',e,w,q,w',w'',z,i,i₀,i₁⟩ := s.issue k md (b.1 _ r) o t
  obtain ⟨π,g,x,j₀⟩ := e.root
  have ma := ((h.upper _ _ _).mp a).2.1
  refine ⟨?_,F,ℓ,R,Y',j',e,w,q,w',w'',h.shift e.issuer z b.1 i₀ i₁ ma d₀ w q r,π,g,x,(j₀ a₀.emb).1⟩
  intro claim
  obtain ⟨⟨_,_,_,_,b₁,b₂,b₃⟩,_⟩ := (h.rule.2 _ _ ma (b.1 _ r)).mp claim
  obtain ⟨rfl,_⟩ := ordered_inj (y.symm.trans b₁)
  obtain ⟨rfl,_⟩ := ordered_inj b₂
  exact not_self ((ord_mem e.issuer.h.1.1 md).1 _ k _ b₃)

end IU13B2.Dyadic.InternalTree.Loom
