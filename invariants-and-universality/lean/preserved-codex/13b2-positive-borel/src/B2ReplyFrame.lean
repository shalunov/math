import B2DescentBook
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

theorem descentBook.realize (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (o : V.Ordinal j) (p : playBase G δ (V.ordered X f) τ W A)
    (l : Inaccessible V δ) (q : V.atPair L (V.ordered f r) β) :
    V.mem τ β ∧ ∃ μ N T U D, r = V.ordered μ N ∧ V.mem μ δ ∧
      playRow V G.C A (V.app W τ) β (plusThree V β) U D T ∧
      namedClipping G a₀.H δ (V.ordered X f) (V.app W τ) T μ N ∧
      replyReads G a₀.H δ (V.ordered X f) μ β U D N := by
  obtain ⟨_,_,b,s,_,_,μ,N,_,_,_,e,z,rfl,rfl,rfl,k,T,t,w⟩ := (h.reply _ _ _).mp q
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  have ob := ord_mem (ordinal_succ_native o) b
  obtain ⟨U,D,d⟩ := t.frame (plusThree.ordinal ob) (plusThree.above ob) p.stages s
  obtain ⟨_,_,c⟩ := p.expose l a₀.levelsOk d
  have y := (widthFragment.read (G := G) a₀.levelsOk k).mp w
  exact ⟨s,μ,N,T,U,D,z,k,d,y,c _ _ k y⟩

theorem descentBook.lower (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (o : V.Ordinal j) (p : playBase G δ (V.ordered X f) τ W A)
    (l : Inaccessible V δ) (q : V.atPair K (V.ordered f m) α)
    (s : V.atPair Q m r) :
    ∃ β, V.mem β α ∧ V.mem (plusThree V β) (V.succ α) ∧ V.atPair L (V.ordered f r) β ∧
      V.mem τ β ∧ ∃ κ y μ N T U D, m = V.ordered κ y ∧ r = V.ordered μ N ∧
        V.mem μ κ ∧ playRow V G.C A (V.app W τ) β (plusThree V β) U D T ∧
        replyReads G a₀.H δ (V.ordered X f) μ β U D N := by
  obtain ⟨_,_,a,b,e⟩ := h.rule.1 _ s
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  obtain ⟨⟨κ,μ,y,N,rfl,rfl,u⟩,i⟩ := (h.rule.2 _ _ a b).mp s
  obtain ⟨v,_,z,_⟩ := (h.upper _ _ _).mp q
  obtain ⟨β,x,_,t,g⟩ := i.at_upper (ordinal_succ_native o) v z q
  obtain ⟨w,_,_,T,U,D,e,_,d,_,c⟩ := h.realize o p l g
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact ⟨β,x,t,g,w,_,_,_,_,T,U,D,rfl,rfl,u,d,c⟩


end IU13B2.Dyadic.InternalTree.Loom
