import B2PolicyExtend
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

theorem descentBook.initial
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (s : tableState a₀ ξ B j K L yy II JJ KK LL)
    (w : wordAt a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy) a₀.ext.empty ww) :
    ∃ α, a₀.ext.mem α (a₀.emb.j (V.succ j)) ∧
      a₀.ext.atPair KK (a₀.ext.ordered ww (a₀.ext.app a₀.F (a₀.ext.app II a₀.ext.empty))) α := by
  have q := w.2.2
  rw [rootWord.empty w,← a₀.emb.zero] at q
  obtain ⟨κ,N,p,e,m,_⟩ := z.start
  obtain ⟨a,b',t,_⟩ := (h.upper _ _ _).mp m
  have u := (a₀.emb.mem _ _).mpr t
  refine ⟨_,u,(s.up _ _ _).mpr ?_⟩
  rw [rootWord.empty w,e,← a₀.emb.zero]
  refine ⟨(a₀.emb.mem _ _).mpr a,(a₀.emb.mem _ _).mpr b',u,?_,
    _,_,_,_,_,(moveTag.lift a₀.emb).mpr rfl,q,?_⟩
  · rw [← a₀.emb.ordered,columnInclusion]
    exact m
  rw [a₀.emb.zero]
  exact fun _ => ⟨fun t => (a₀.ext.laws.empty_spec _ t).elim,And.left⟩

theorem descentBook.repeated
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (t : responseLedger a₀ d Q RR PP II JJ)
    (s : tableState a₀ ξ B j K L yy II JJ KK LL)
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (s₀ : entrySymbol G c) (q : cofinalSystems a₀ d)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (tree : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)) :
    finiteChallenge a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)
      RR a₀.F PP II (a₀.emb.j d) KK (a₀.emb.j (V.succ j)) LL := by
  refine ⟨⟨_,(sectionLevels.read _ _ _ _).1⟩,tree,fun _ => h.initial z s,?_,?_⟩
  · exact fun _ _ _ _ => h.shrink p₀ l t s
  exact fun _ _ _ _ _ u v e n b' r _ => h.extendMove p₀ l t s z s₀ q d₀ u v e n b' r

theorem descentBook.excludes
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (t : responseLedger a₀ d Q RR PP II JJ)
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx RR PP II JJ)
    (s₀ : entrySymbol G c) (q : cofinalSystems a₀ d)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (tree : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)) :
    ¬ ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy := by
  obtain ⟨U,T,u⟩ := visibleColumns.make (a₀.emb.j ξ) yy (a₀.emb.j B) (a₀.emb.j (V.succ j))
    (a₀.emb.j K) (a₀.emb.j L) a₀.table.1 t.run.indices t.replies
  exact fun r => (h.repeated p₀ l t u z s₀ q d₀ tree).avoid t.run a₀.table.1 (sectionLevels.passes.mpr r)


end IU13B2.Dyadic.InternalTree.Loom
