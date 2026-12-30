import B2RetainedStep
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

/-- Legal infinite challenge on one sign. All four sequences and the
    position graph are internal objects of the given Levy extension. -/
def tagRun (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ : V.obj) (x : a.ext.obj) :=
  ∃ γ H A j i τ W A₀ B₀ b S K L Q R P I J,
    prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b ∧
    descentBook G a X ξ τ W A₀ j S K L Q ∧
    responseLedger a d Q R P I J ∧ tagPolicy G a d c X ξ τ W A₀ j K L x R P I J

theorem tagRun.excludes (l : Woodin V δ) (s : entrySymbol G c)
    (q : cofinalSystems a₀ d) (r : lengthRead V δ (V.app a₀.H δ) d)
    (h : tagRun G a₀ d c X ξ xx)
    (v : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)) :
    ¬ ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,t,a,z⟩ := h
  exact t.excludes p l a z s q r v

theorem projectionWitness.tagged (l : Woodin V δ) (s : entrySymbol G c)
    (q : cofinalSystems a₀ d) (r : lengthRead V δ (V.app a₀.H δ) d)
    (v : projectionWitness (levyPresentation V δ) R ξ P Q)
    (a : issuedTree G a₀ d c P ξ) (b₁ : issuedTree G a₀ d c Q ξ)
    (x : a₀.ext.mem xx (C a₀.ext)) (y : a₀.ext.mem yy (C a₀.ext)) :
    (tagRun G a₀ d c P ξ xx → reachedSide G a₀ d c Q ξ xx yy) ∧
    (tagRun G a₀ d c Q ξ xx → reachedSide G a₀ d c P ξ xx yy) ∧
    ¬ (tagRun G a₀ d c P ξ xx ∧ tagRun G a₀ d c Q ξ xx) := by
  obtain ⟨u,t⟩ := v.2 a₀.gen
  have p : tagRun G a₀ d c P ξ xx → ¬ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j P) xx yy :=
    fun h => h.excludes l s q r (t xx yy).1
  have g : tagRun G a₀ d c Q ξ xx → ¬ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j Q) xx yy :=
    fun h => h.excludes l s q r (t xx yy).2
  have e := u.covers xx yy x y
  exact ⟨fun h => (b₁.criterion _ _).mpr (e.resolve_left (p h)),
    fun h => (a.criterion _ _).mpr (e.resolve_right (g h)),
    fun ⟨z,w⟩ => g w (e.resolve_left (p z))⟩


end IU13B2.Dyadic.InternalTree.Loom
