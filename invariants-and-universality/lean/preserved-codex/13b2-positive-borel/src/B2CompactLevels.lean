import B2CompactTransfer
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


theorem descentBook.replyLevel
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (r : V.atPair L (V.ordered f (V.ordered κ Y)) α) :
    V.mem α (V.succ j) ∧ V.mem τ α ∧
    rankFragment V V.omega V.empty δ a₀.H G.C (V.app W τ) A X f κ Y α (plusThree V α) := by
  obtain ⟨_,_,z,y,_,_,_,_,_,_,_,a,b,rfl,rfl,rfl,t⟩ := (h.reply _ _ _).mp r
  obtain ⟨rfl,rfl⟩ := ordered_inj a
  obtain ⟨rfl,rfl⟩ := ordered_inj b
  exact ⟨z,y,t⟩

theorem descentBook.reenter
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (y₀ : V.mem β (V.succ j)) (t₁ : V.mem τ β)
    (tag : moveTag V m ν p (V.succ n) v N) (m₀ : V.mem m (V.app a₀.H δ))
    (nw : V.mem n V.omega) (a : takeBits V x (V.succ n) u) (b : takeBits V y (V.succ n) v)
    (tree : levelTree V ξ (sectionLevels V X x y))
    (entry : V.mem (V.ordered (V.succ n) (V.ordered u (V.ordered v w))) X)
    (t : rankFragment V V.omega V.empty δ a₀.H G.C (V.app W τ) A X w ν N β (V.succ β)) :
    wordAt V ξ (sectionLevels V X x y) (V.succ n) w ∧ V.atPair K (V.ordered w m) β := by
  have sn := V.laws.infinity.1.2 _ nw
  have hit := ((sectionLevels.read V X x y).2 _ sn w).mpr ⟨_,_,_,_,_,a,b,rfl,rfl,rfl,entry⟩
  have g := tree.1 _ sn _ hit
  refine ⟨⟨sn,hit,g⟩,(h.upper _ _ _).mpr ⟨h.words _ _ sn g,m₀,y₀,?_,
    ν,p,_,v,N,tag,sn,g,?_⟩⟩
  · exact ⟨t₁,w,m,ν,_,N,_,_,rfl,tag,rfl,rfl,t⟩
  intro z
  exact (V.laws.empty_spec n (z ▸ at_top V n : V.mem n V.empty)).elim

end IU13B2.Dyadic.InternalTree.Loom
