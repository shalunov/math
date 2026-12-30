import B2CofinalNames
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.testInput (l : subtreeQuotient V A B f I K E F L q)
    (sub : V.sub A X) (e : V.atPair L g₀ a) :
    V.mem g₀ A ∧ ∃ D, fiberIndex V I K f a D ∧ V.Map g₀ D X := by
  obtain ⟨h,b,D,Y,w,o,r,s',v,u,n⟩ := l.classes.entry e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
  obtain ⟨_,d,t⟩ := c₀.base.first _ _ s'
  rw [← map_at c₀.base.arrow.1 d] at t
  exact ⟨o,_,⟨r,u,(t _ r).mp v⟩,n.1,fun _ z => ⟨sub _ (n.2 _ z).1,(n.2 _ z).2⟩⟩

include c₀ in
theorem fiberModel.testMem (l : subtreeQuotient V A B f I K E F L q)
    (sub : V.sub A X) (e : V.atPair L g₀ a) (v : V.atPair (V.app f g₀) a x)
    (d : V.atPair L g₁ b) (t : V.atPair (V.app f g₁) b y) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.mem x y := by
  obtain ⟨o,_,i,m⟩ := c₀.testInput l sub e
  obtain ⟨r,_,k,n⟩ := c₀.testInput l sub d
  exact c₀.literalMem i m o v k n r t


end IU13B2.Dyadic.InternalTree.Loom
