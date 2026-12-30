import B2ReplyLedger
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

theorem prefixRanks.clock (p : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b) :
    V.Ordinal j ∧ V.mem τ j := by
  have v := p.1.large
  obtain ⟨o,_,k,_⟩ := v.chosen.1.heights v.height
  exact ⟨o,o.1 _ k _ p.1.small⟩

theorem prefixRanks.onWord (p : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (q : V.mem n V.omega) (v : V.Map f n ξ) :
    playBase G δ (V.ordered X f) τ W A₀ :=
  ⟨p.1.rank,p.1.lower,p.1.woodin,p.2 _ _ q v,p.1.inputs⟩

theorem descentBook.shrink
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (t : responseLedger a₀ d Q RR PP II JJ)
    (s : tableState a₀ ξ B j K L yy II JJ KK LL)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) ii ww)
    (u : a₀.ext.mem nn a₀.ext.omega)
    (z : a₀.ext.mem bb (a₀.emb.j (V.succ j)))
    (r : a₀.ext.atPair KK (a₀.ext.ordered ww (a₀.ext.app a₀.F (a₀.ext.app II nn))) bb) :
    ∃ β, a₀.ext.mem β bb ∧ a₀.ext.mem β (a₀.emb.j (V.succ j)) ∧
      a₀.ext.atPair LL (a₀.ext.ordered ww nn) β := by
  obtain ⟨m,R,_,_,e,g,q⟩ := t.old u
  obtain ⟨n,nw,rfl⟩ := actual_inclusion_nat a₀.emb w.1
  obtain ⟨f,mf,rfl⟩ := rank_old_map a₀.emb nw w.2.2
  obtain ⟨α,_,rfl⟩ := (a₀.emb.members _ _).mp z
  obtain ⟨v,_,_,a,b₁⟩ := (s.up _ _ _).mp r
  rw [← e,← a₀.emb.ordered,columnInclusion] at a
  obtain ⟨β,c,_,d₁,_⟩ := h.lower p₀.clock.1 (p₀.onWord nw mf) l.1 a q
  have y := (a₀.emb.mem _ _).mpr ((h.reply _ _ _).mp d₁).2.2.1
  refine ⟨_,(a₀.emb.mem _ _).mpr c,y,(s.down _ _ _).mpr ⟨v,u,y,b₁,?_⟩⟩
  rw [← g,← a₀.emb.ordered,columnInclusion]
  exact d₁


end IU13B2.Dyadic.InternalTree.Loom
