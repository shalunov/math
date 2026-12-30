import B2CompactLevels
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


/-- A genuine low offer at any retained occurrence transfers to the
    same tag and the same two bit traces at the prescribed occurrence.
    The realizing extra coordinate may change. -/
theorem firstBook.reenter {f₀ : V.obj}
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ) (a : entrySymbol G c)
    (k : V.Card κ) (ow : V.mem V.omega κ) (nk : V.mem ν κ)
    (r : V.atPair L (V.ordered f (V.ordered κ Y)) α)
    (r' : V.atPair L (V.ordered f₀ (V.ordered κ Y)) β)
    (p₀ : V.mem f₀ (V.app W τ))
    (nw : V.mem n V.omega) (fw : V.sub f w)
    (tag : moveTag V m ν p (V.succ n) v N) (t : V.atPair K (V.ordered w m) α)
    (q : freshRecord G a₀ d c X τ W A₀ w (V.succ n) u v α ν N)
    (tx : takeBits V x (V.succ n) u) (ty : takeBits V y (V.succ n) v)
    (tree : levelTree V ξ (sectionLevels V X x y)) :
    ∃ g, V.sub f₀ g ∧ wordAt V ξ (sectionLevels V X x y) (V.succ n) g ∧
      V.atPair K (V.ordered g m) β := by
  obtain ⟨_,_,_,_,_,_,_,_,z,_,_,_,_,_,zm,args,hit,_⟩ := q
  have s := h.arena
  have tr := s.lower.trans s.rank (at_top _ _)
  obtain ⟨_,u₀⟩ := h.book.upperRow tag t
  have y₀ := (sharp_ambient_ordered_mem_fields tr (u₀.pushed a₀.levelsOk hit)).2
  have base {g} (gf : V.mem g (V.app W τ)) : playBase G δ (V.ordered X g) τ W A₀ :=
    ⟨s.rank,s.lower,s.woodin,rank_limit_closed_ordered s.lower s.rank h.floor.1 s.parameter gf,s.inputs⟩
  obtain ⟨az,ta,v₀⟩ := h.book.replyLevel r
  obtain ⟨bz,tb,v₁⟩ := h.book.replyLevel r'
  have o := ordinal_succ_native s.large.matching.1
  obtain ⟨g,e,y₁,t₀⟩ := rankFragment.nextTransfer (base (rank_subset_mem s.lower y₀ fw))
    (base p₀) l a₀.levelsOk h.floor k ow nk (ord_mem o az) ta (ord_mem o bz) tb
    a zm args hit fw u₀ v₀ v₁
  exact ⟨g,e,h.book.reenter bz tb tag ((h.book.upper _ _ _).mp t).2.1 nw tx ty tree y₁ t₀⟩

end IU13B2.Dyadic.InternalTree.Loom
