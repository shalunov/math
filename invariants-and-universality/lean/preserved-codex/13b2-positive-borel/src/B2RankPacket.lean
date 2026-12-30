import B2MinusMoves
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

variable {G : SharpEMDecoder V} {A₀ B₀ : V.obj}

theorem arenaRanks.narrow (h : arenaRanks G δ X γ H A j i τ W A₀ B₀ b)
    (q : V.mem Y (V.app W τ)) :
    arenaRanks G δ Y γ H A j i τ W A₀ B₀ b := by
  have l := h.large
  exact ⟨⟨l.bound,l.height,l.large,h.contain.1 _ q,l.parameters,l.chosen⟩,
    h.rank,h.lower,h.woodin,q,h.inputs,h.small,h.bound,h.cap,h.limit⟩

def prefixRanks (G : SharpEMDecoder V) (δ X ξ γ H A j i τ W A₀ B₀ b : V.obj) :=
  arenaRanks G δ X γ H A j i τ W A₀ B₀ b ∧
    ∀ n f, V.mem n V.omega → V.Map f n ξ → V.mem (V.ordered X f) (V.app W τ)

theorem prefixRanks.make (G : SharpEMDecoder V) (t : allLiteralTails V)
    (o : V.Ordinal δ) (X ξ : V.obj) :
    ∃ γ H A j i τ W A₀ B₀ b, prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b := by
  obtain ⟨Z,z⟩ := V.cartesian V.omega ξ
  obtain ⟨U,p⟩ := fullBox.make V (V.pair X X) (V.power Z)
  obtain ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,h⟩ := arenaRanks.make G t o (V.pair X U)
  have sub := h.lower.trans h.rank (at_top _ _) _ h.parameter
  have tr := h.lower.trans h.rank (at_top _ _) _ (sub _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))
  refine ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,h.narrow (sub _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))),?_⟩
  intro n f nw nf
  apply tr
  apply p.pair ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  apply (V.laws.power_spec _ _).mpr
  intro e v
  obtain ⟨k,m,rfl⟩ := nf.1 _ v
  exact (product_entry z _ _).mpr ⟨V.omega_ord.1 _ nw _ m,(nf.2 _ m).1⟩


end IU13B2.Dyadic.InternalTree.Loom
