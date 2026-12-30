import B2OwnReplyApply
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



theorem firstBook.largeReply
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (sym : fullSymbol G Z₂) (q₀ : bendSymbol G q) (args : bendArgs V Z₀ Z₂)
    (kd : V.mem κ δ) (m₀ : V.Map Z₀ V.omega (V.app a₀.H κ))
    (tag : moveTag V m μ p n v N) (act : V.atPair K (V.ordered f m) j)
    (hit : V.atPair N c z) (u : V.mem θ δ) :
    ∃ ν Y, V.mem θ ν ∧ V.mem κ ν ∧ V.mem ν δ ∧
      V.atPair L (V.ordered f (V.ordered ν Y)) j ∧ V.atPair Y q Z₀ := by
  have s := a₀.levelsOk
  have ar := h.arena
  have t := (h.book.upperRow tag act).2
  have base : playBase G δ (V.ordered X f) τ W A₀ :=
    ⟨ar.rank,ar.lower,ar.woodin,t.pushed s hit,ar.inputs⟩
  obtain ⟨_,_,_,_,κ',p',n',v',N',e,nw,mf,_⟩ := (h.book.upper _ _ _).mp act
  obtain rfl := tag.inj e |>.2.2.1
  obtain ⟨β,P,R,Z,U,b₁,b₂,b₃,b₄⟩ := h.markOnce l d₀ sym.restrict base nw mf
  have bank : bookAhead G a₀ d X τ W A₀ j i L f β P R Z₂ Z U :=
    ⟨base,sym.restrict,b₁,b₂,b₃,b₄⟩
  obtain ⟨σ,_,sd,ls,ik,_⟩ := a₀.highRank l
    (s.ordinals l.1.1.1 (at_top _ _) _ kd) u
  have ks := ordinal_in_actual_rank l.1.1.1 s (below_top sd) (ord_mem l.1.1.1 kd) ik
  obtain ⟨ν,Y,sn,row,r⟩ := b₄ σ sd
  have o := ord_mem l.1.1.1 row.large
  have kn := o.1 _ sn _ ks
  exact ⟨ν,Y,o.1 _ sn _ ls,kn,row.large,row.late,
    bank.storeAt h l.1 r row sym q₀ (fixedMapUp (s.mono l.1.1.1 (below_top row.large) kn) m₀) args⟩


end IU13B2.Dyadic.InternalTree.Loom
