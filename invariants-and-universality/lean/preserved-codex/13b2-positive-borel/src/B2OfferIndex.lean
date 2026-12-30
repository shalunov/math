import B2OfferHigh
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

def recordHit (a : actualAlphabet V δ) (d p κ N : V.obj) (i : a.ext.obj) :=
  a.ext.mem i a.ext.omega ∧
  a.ext.app a.F i = a.emb.j (V.ordered κ (V.ordered p N)) ∧
  a.ext.app (a.emb.j d) (a.ext.app a.F i) = a.emb.j κ ∧
  ∀ j, a.ext.mem j i → a.ext.mem (a.ext.app (a.emb.j d) (a.ext.app a.F j)) (a.emb.j κ)

theorem actualRoster.index (r : actualRoster G a₀ Z B T X p F)
    (od : V.Ordinal δ) (l : lengthRead V δ (V.app a₀.H δ) d)
    {j' : a₀.ext.obj} (i : V.mem j δ) (m : V.mem j F) (y : a₀.ext.mem j' a₀.ext.omega)
    (h : a₀.ext.app a₀.F j' = a₀.emb.j (V.app a₀.ρ j))
    (k : ∀ e, a₀.ext.mem e j' → a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F e))
      (a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F j'))) :
    ∃ κ N, lawfulWidth V V.omega δ Z κ ∧ V.mem N (V.app a₀.H δ) ∧
      namedClipping G a₀.H δ X B T κ N ∧ recordHit a₀ d p κ N j' := by
  obtain ⟨_,κ,N,_,_,A,o,s,rfl,rfl,e,_,t⟩ := (r _).mp m
  obtain ⟨_,f⟩ := a₀.levelsOk.1
  obtain rfl := map_at f s
  have eq := map_at a₀.rankMap e
  have x := (a₀.rankMap.2 _ i).1
  rw [eq] at x h
  have g : a₀.ext.app (a₀.emb.j d) (a₀.ext.app a₀.F j') = a₀.emb.j κ := by
    rw [h,lift_app a₀.emb l.1 x,l.2 _ _ o.1 x]
  refine ⟨κ,N,o,?_,t,y,h,g,fun _ z => g ▸ k _ z⟩
  have tr := a₀.levelsOk.trans od (at_top _ _)
  have tail := tr _ (tr _ x _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tr _ (tr _ tail _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))


end IU13B2.Dyadic.InternalTree.Loom
