import B2FailedColumn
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

/-- A violation is internal to the same play. Its clock need not
    correspond to an external natural number. -/
def tapeFailure (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ : V.obj) (x y : a.ext.obj) :=
  ∀ γ H A j i τ W A₀ B₀ b B K L Q, prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b →
    descentBook G a X ξ τ W A₀ j B K L Q →
    ∀ rules R P I J, tagPolicy G a d c X ξ τ W A₀ j K L x rules P I J →
      secondFilter a.ext rules P (a.emb.j (V.app a.H δ)) y R →
      a.ext.Map I a.ext.omega a.ext.omega →
      (∀ n, a.ext.mem n a.ext.omega → LeastLegal a.ext R a.F (a.ext.app P n) (a.ext.app I n)) →
      a.ext.Map J a.ext.omega (a.emb.j (V.app a.H δ)) →
      ∃ n, firstViolation a.ext a.F I J (a.emb.j Q) n ∧
        ∃ m r, a.emb.j m = a.ext.app a.F (a.ext.app I n) ∧
          a.emb.j r = a.ext.app J n ∧ badReply V j K L B m r

theorem tapeFailure.ofProjection (l : Woodin V δ) (s : entrySymbol G c)
    (q : cofinalSystems a₀ d) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (tree : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy))
    (g : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy) :
    tapeFailure G a₀ d c X ξ xx yy := by
  intro γ H A j i τ W A₀ B₀ b B K L Q p h rules R P I J z a w m v
  have u : ¬∀ n, a₀.ext.mem n a₀.ext.omega →
      a₀.ext.atPair (a₀.emb.j Q) (a₀.ext.app a₀.F (a₀.ext.app I n)) (a₀.ext.app J n) := by
    intro r
    obtain ⟨_,_,_,_,e⟩ := h.twoInputs p l s q d₀ z a w m v r tree
    exact e g
  obtain ⟨n,k⟩ := firstViolation.pick a₀.table.1 w v u
  exact ⟨n,k,h.badAt w v k⟩


end IU13B2.Dyadic.InternalTree.Loom
