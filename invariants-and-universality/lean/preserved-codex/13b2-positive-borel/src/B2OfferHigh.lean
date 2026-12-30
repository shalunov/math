import B2OfferRoster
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ}

def actualRoster (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (Z B T X p F : V.obj) :=
  ∀ i, V.mem i F ↔ V.mem i δ ∧
    offerRow V V.omega V.empty δ Z a.H G.C B T X a.ρ p i

theorem actualRoster.high (r : actualRoster G a₀ Z B T X p F)
    (v : Woodin V δ) (q : typeDiagram G δ a₀.H X U D H)
    (y : V.mem p (V.app a₀.H δ)) (u : V.sub Z (V.app a₀.H δ))
    (l : lengthRead V δ (V.app a₀.H δ) d)
    (s : ∀ i, V.mem i δ → V.app R i = V.app d (V.app a₀.ρ i)) :
    highOffers V δ R F := by
  intro b e
  obtain ⟨κ,i,k,c,o,g⟩ := woodin_strong_above v a₀.levelsOk u e
  obtain ⟨N,n,t⟩ := q.clip k B T
  obtain ⟨A,m,h,w⟩ := cleanType a₀.levelsOk n
  have z {x y} := @rank_limit_closed_ordered V δ a₀.H x y a₀.levelsOk v.1.1.1
    (inaccessible_no_last_rank v.1)
  have pr := z (a₀.levelsOk.ordinals v.1.1.1 (at_top _ _) _ k) (z y m)
  obtain ⟨j,l',b'⟩ := a₀.onto _ pr
  obtain ⟨_,f⟩ := a₀.levelsOk.1
  have f' := (f.2 κ (below_top k)).2
  have pair := (a₀.rankMap.2 _ l').2
  rw [b'] at pair
  refine ⟨j,l',(r _).mpr ⟨l',κ,A,_,_,_,lawfulWidth.iff.mpr ⟨k,o,c,g⟩,f',rfl,rfl,pair,h,
    fun c z => (w c z).trans (t c z)⟩,?_⟩
  rwa [s _ l',b',l.2 _ _ k pr]


end IU13B2.Dyadic.InternalTree.Loom
