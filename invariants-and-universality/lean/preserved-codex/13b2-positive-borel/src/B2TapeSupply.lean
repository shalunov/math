import B2TapeFailure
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

def readyTape (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ : V.obj) (x y : a.ext.obj) :=
  tapeFailure G a d c X ξ x y ∧
  ∃ γ H A j i τ W A₀ B₀ b B K L Q,
    prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b ∧
    descentBook G a X ξ τ W A₀ j B K L Q ∧
    ∀ t, a.ext.mem t a.ext.omega →
      ∃ e m Y, a.ext.mem e a.ext.omega ∧ a.ext.mem t e ∧
        (∀ i, a.ext.mem i e → a.ext.mem (a.ext.app (a.emb.j d) (a.ext.app a.F i))
          (a.ext.app (a.emb.j d) (a.ext.app a.F e))) ∧
        a.ext.app a.F e = a.emb.j m ∧ rootOffer G a d c X τ W A₀ j K (a.emb.j m) ∧
        V.atPair Q m (V.ordered V.omega Y) ∧
        V.atPair L (V.ordered V.empty (V.ordered V.omega Y)) (V.succ τ)

theorem readyTape.ofProjection (l : Woodin V δ) (s : entrySymbol G c)
    (q : cofinalSystems a₀ d) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (a : issuedTree G a₀ d c X ξ)
    (tree : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy))
    (g : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy) :
    readyTape G a₀ d c X ξ xx yy := by
  obtain ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,_,p,_⟩ := a
  obtain ⟨B,K,L,Q,h⟩ := descentBook.make G a₀ X ξ τ W A₀ j
  obtain ⟨_,_,r⟩ := sectionLevels.passes.mpr g
  obtain ⟨_,w,_⟩ := r _ a₀.ext.laws.infinity.1.1
  exact ⟨tapeFailure.ofProjection l s q d₀ tree g,γ,H,A,j,i,τ,W,A₀,B₀,b,B,K,L,Q,p,h,
    fun _ => h.rootSupply p l s q d₀ w⟩


end IU13B2.Dyadic.InternalTree.Loom
