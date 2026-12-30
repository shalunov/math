import B2OfferIndex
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

theorem typeDiagram.late (q : typeDiagram G δ a₀.H X U D H)
    (v : Woodin V δ) (l : lengthRead V δ (V.app a₀.H δ) d)
    (y : V.mem p (V.app a₀.H δ)) (u : V.sub Z (V.app a₀.H δ))
    (B T : V.obj) :
    ∃ F, actualRoster G a₀ Z B T X p F ∧
      ∀ b, a₀.ext.mem b a₀.ext.omega → ∃ i κ N,
        a₀.ext.mem b i ∧ lawfulWidth V V.omega δ Z κ ∧ V.mem N (V.app a₀.H δ) ∧
        namedClipping G a₀.H δ X B T κ N ∧ recordHit a₀ d p κ N i := by
  obtain ⟨F,f⟩ := offerRow.roster V δ Z a₀.H G.C B T X a₀.ρ p
  have r : actualRoster G a₀ Z B T X p F := f
  obtain ⟨R,m,w⟩ := joinMaps a₀.rankMap l.1
  have g := r.high v q y u l w
  have z i (k : V.mem i δ) :
      a₀.ext.app (a₀.emb.j d) (a₀.emb.j (V.app a₀.ρ i)) = a₀.emb.j (V.app R i) := by
    rw [w _ k,lift_app a₀.emb l.1 (a₀.rankMap.2 _ k).1]
  refine ⟨F,r,?_⟩
  intro b h
  obtain ⟨i,j,a,c,jd,jf,e,t⟩ := a₀.offers R F m g (a₀.emb.j d) z b h
  obtain ⟨κ,N,p₀,p₁,p₂,p₃⟩ := r.index v.1.1.1 l (j' := i) jd jf a e t
  exact ⟨i,κ,N,c,p₀,p₁,p₂,p₃⟩


end IU13B2.Dyadic.InternalTree.Loom
