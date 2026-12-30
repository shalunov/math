import B2RepeatedDescent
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

theorem prefixRanks.room (p : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b) :
    V.mem (V.succ (V.succ (V.succ τ))) j := by
  obtain ⟨o,_,k,_⟩ := p.1.large.chosen.1.heights p.1.large.height
  have z {x} (h : V.mem x γ) : V.mem (V.succ x) γ := by
    have g := p.1.large.bound
    apply (ord_compare (ordinal_succ_native (ord_mem g h)) g).resolve_left
    intro r
    apply p.1.limit
    refine ⟨_,h,V.laws.ext _ _ fun y => ⟨r _,fun u => ?_⟩⟩
    exact ((V.mem_succ _ _).mp u).elim (g.1 _ h _) (fun e => e.symm ▸ h)
  exact o.1 _ k _ (z (z (z p.1.small)))

theorem descentBook.writeReply
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Inaccessible V δ) (w : V.mem n V.omega) (a : V.Map f n ξ)
    (k : V.mem μ δ) (o : V.mem β (V.succ j)) (t : V.mem τ β) :
    ∃ N, V.mem (V.ordered μ N) (V.app a₀.H δ) ∧
      V.atPair L (V.ordered f (V.ordered μ N)) β := by
  have m := p.onWord w a
  have v := ord_mem (ordinal_succ_native p.clock.1) o
  obtain ⟨R,q⟩ := fullBox.make V G.C A₀
  obtain ⟨T,_,r⟩ := rankTape.make G q (plusThree.ordinal v) β
  obtain ⟨U,D,y⟩ := r.frame (plusThree.ordinal v) (plusThree.above v) m.stages t
  obtain ⟨Y,d,_⟩ := m.expose l a₀.levelsOk y
  obtain ⟨N,u,c⟩ := d.clip k (V.app W τ) T
  have b₁ := rank_limit_closed_ordered a₀.levelsOk l.1.1 (inaccessible_no_last_rank l)
    (a₀.levelsOk.ordinals l.1.1 (at_top _ _) _ k) u
  exact ⟨N,b₁,(h.reply _ _ _).mpr ⟨h.words _ _ w a,b₁,o,t,f,_,μ,N,_,_,_,rfl,rfl,
    rfl,rfl,rfl,y.fragment a₀.levelsOk k c⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
