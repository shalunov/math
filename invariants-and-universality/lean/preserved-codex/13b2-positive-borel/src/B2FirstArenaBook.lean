import B2FirstArenaRank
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

structure firstBook (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (X ξ γ H A j i τ W A₀ B₀ b B K L Q : V.obj) : Prop where
  arena : arenaRanks G δ X γ H A j i τ W A₀ B₀ b
  floor : firstArenaRank V X δ τ
  book : descentBook G a X ξ τ W A₀ j B K L Q

theorem firstBook.make (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (t : allLiteralTails V) (l : Inaccessible V δ) (X ξ : V.obj) :
    ∃ γ H A j i τ W A₀ B₀ b B K L Q, firstBook G a X ξ γ H A j i τ W A₀ B₀ b B K L Q := by
  obtain ⟨τ,W,y,d,x,floor⟩ := firstArenaRank.exists_rank t l X
  obtain ⟨A₀,_,_,_,_,_,_,e₀⟩ := sharp_actual_em_literal_frame_rows G (V.app W τ) V.empty
  obtain ⟨B₀,b,rd⟩ := replyBound.make V G.C A₀ τ
  obtain ⟨η,R,o,u,l',r⟩ := contains_issued_parameter y.ord b
  have bv := ordinal_in_actual_rank o l' (at_top _ _) rd.2.1 r
  obtain ⟨γ,k⟩ := playCap.make t o
  have s := k.1.1 _ k.2.1 _ u
  obtain ⟨H,h⟩ := levels.exists_of_ordinal k.1
  obtain ⟨A,_,_,_,_,_,_,e⟩ := sharp_actual_em_literal_frame_rows G (V.app H γ) V.empty
  obtain ⟨_,_,g⟩ := localPlayPair.exists_pair G A t k.1
  obtain ⟨j,i,p⟩ := g.least
  obtain ⟨B,K,L,Q,m⟩ := descentBook.make G a X ξ τ W A₀ j
  have q : V.mem X (V.app H γ) := by
    apply h.mono k.1 (at_top _ _) s
    rwa [h.agree y.levelsOk k.1 (below_top s) (at_top _ _)]
  exact ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,B,K,L,Q,
    ⟨⟨⟨k.1,h,k.1.1 _ s _ d,q,e.env,p⟩,y.ord,y.levelsOk,d,x,e₀.env,s,rd,
      k.1.1 _ k.2.1 _ bv,k.2.2.1⟩,floor,m⟩⟩

theorem firstBook.clears
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Inaccessible V δ)
    (tag : moveTag V m κ p n v N) (k : V.atPair K (V.ordered f m) j)
    (fresh : freshRecord G a₀ d c X τ W A₀ f n u v j κ N) :
    ¬rivalOccurrence V ξ j K L f m n κ β :=
  h.book.noWordRival h.arena l h.floor tag k fresh


end IU13B2.Dyadic.InternalTree.Loom
