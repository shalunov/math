import B2FactorType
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

theorem actualAlphabet.fresh_systems (a : actualAlphabet V δ) (w : Woodin V δ) :
    ∃ d, lengthRead V δ (V.app a.H δ) d ∧
      ∀ Z b, V.sub Z (V.app a.H δ) → V.mem b δ → ∃ κ, V.mem b κ ∧ V.mem κ δ ∧ V.Card κ ∧
        ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ R, moveSystem a Z κ θ d R := by
  obtain ⟨d,d₀,m,l,t,_⟩ := a.high_ground w
  refine ⟨d,m,?_⟩
  intro Z b z u
  obtain ⟨κ,g,k,h,c,p⟩ := woodin_strong_above w a.levelsOk z u
  refine ⟨κ,g,k,h,?_⟩
  intro θ o e
  have v := strong_issuers a.levelsOk w.1 z k c o e p
  obtain ⟨R,r⟩ := issueRule.exists w.1 a.levelsOk z k c o e m
  refine ⟨R,m,w.1,k,c,r,?_⟩
  intro A y f n
  obtain ⟨D,q⟩ := a.stock w.1 z k c o e y f n
  refine highStock.lift a m l t ⟨D,?_,q⟩
  intro i xi
  obtain ⟨ℓ,x,y₀,z₀⟩ := two_below w.1 k xi
  obtain ⟨R',Y,j,code⟩ := v.2.2 ℓ z₀ x
  obtain ⟨move⟩ := choose_local_move (issuerCode.read w.1 a.levelsOk k c x z₀ o e y n code) f
  obtain ⟨j',b₀,s⟩ := a.onto move.issue.record move.table
  refine ⟨j',b₀,(q _).mpr ⟨b₀,ℓ,R',Y,j,move,s⟩,?_⟩
  rwa [t _ b₀,s,m.local move]

end IU13B2.Dyadic.InternalTree.Loom
