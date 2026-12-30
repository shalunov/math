import B2ShiftedIssuer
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

/-- Choose the wider elastic candidate before moving the upper type.
    In particular this is not an unshifted reply in Q. -/
theorem descentBook.aboveReply
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (nw : V.mem n V.omega) (mf : V.Map f n ξ)
    (y : V.mem β (V.succ j)) (a : V.mem τ β) (k : V.mem κ δ) :
    ∃ μ N T U D H' Z, V.mem κ μ ∧
      V.atPair L (V.ordered f (V.ordered μ N)) β ∧
      playRow V G.C A₀ (V.app W τ) β (plusThree V β) U D T ∧
      namedClipping G a₀.H δ (V.ordered X f) (V.app W τ) T μ N ∧
      replyReads G a₀.H δ (V.ordered X f) μ β U D N ∧
      typeDiagram G δ a₀.H (V.ordered X f) U D H' ∧
      jointMark V δ a₀.H H' a₀.ρ Z ∧ lawfulWidth V V.omega δ Z μ ∧
      chosenStretch G a₀ d (V.ordered X f) U D Z μ := by
  have p := p₀.onWord nw mf
  have v := ord_mem (ordinal_succ_native p₀.clock.1) y
  obtain ⟨R,q⟩ := fullBox.make V G.C A₀
  obtain ⟨T,_,r⟩ := rankTape.make G q (plusThree.ordinal v) β
  obtain ⟨U,D,u⟩ := r.frame (plusThree.ordinal v) (plusThree.above v) p.stages a
  obtain ⟨Y,t,e⟩ := p.expose l.1 a₀.levelsOk u
  obtain ⟨Z,z⟩ := jointMark.make l.1 a₀.levelsOk (H := Y) (fun _ b => ((t.tape _).mp b).1) a₀.rankMap
  obtain ⟨μ,kμ,md,card,ow,s⟩ := woodin_strong_above l a₀.levelsOk z.small k
  have law := lawfulWidth.iff.mpr ⟨md,ow,card,s⟩
  obtain ⟨N,b',c⟩ := t.clip md (V.app W τ) T
  have b₁ := rank_limit_closed_ordered a₀.levelsOk l.1.1.1 (inaccessible_no_last_rank l.1)
    (a₀.levelsOk.ordinals l.1.1.1 (at_top _ _) _ md) b'
  refine ⟨μ,N,T,U,D,Y,Z,kμ,?_,u,c,e _ _ md c,t,z,law,law.stretch d₀ t z⟩
  exact (h.reply _ _ _).mpr ⟨h.words _ _ nw mf,b₁,y,a,f,_,μ,N,_,_,_,rfl,rfl,rfl,rfl,rfl,
    u.fragment a₀.levelsOk md c⟩


end IU13B2.Dyadic.InternalTree.Loom
