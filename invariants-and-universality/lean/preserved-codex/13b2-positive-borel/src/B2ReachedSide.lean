import B2IssuedSigns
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

def reachedSide (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ : V.obj) (x y : a.ext.obj) :=
  ∃ γ H A j i τ W A₀ B₀ b β, prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b ∧
    liveResponse G a X γ H A j i τ W A₀ b β ∧
    branchOffers G a d c X ξ β τ W A₀ x y

theorem issuedTree.criterion (h : issuedTree G a₀ d c X ξ) (x y : a₀.ext.obj) :
    reachedSide G a₀ d c X ξ x y ↔
      ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) x y := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,f,m,t⟩
    refine ⟨f,m,?_⟩
    intro n' n₀
    obtain ⟨n,a,b,r,z,p,_⟩ := t n' n₀
    obtain ⟨_,g,_,_,rfl,_,u,v,s⟩ := p
    refine ⟨_,lift_map a₀.emb g,z,_,_,_,_,_,u,v,rfl,rfl,rfl,?_⟩
    rw [← a₀.emb.ordered,← a₀.emb.ordered,← a₀.emb.ordered,a₀.emb.mem]
    exact s
  intro j₀
  obtain ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,β,p,_,_,k,m⟩ := h
  exact ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,β,p,k,(m x y j₀).1⟩

def signedPlayCoverage (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c R ξ P Q : V.obj) :=
  (∀ x y, a.ext.mem x (C a.ext) → a.ext.mem y (C a.ext) →
    (reachedSide G a d c P ξ x y ↔ ¬ reachedSide G a d c Q ξ x y)) ∧
  ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (reachedSide G a d c P ξ (a.emb.j x) (a.emb.j y) ↔ V.atPair R x y) ∧
    (reachedSide G a d c Q ξ (a.emb.j x) (a.emb.j y) ↔ ¬ V.atPair R x y)

theorem reachedSide.coverage (u : issuedTree G a₀ d c P ξ) (v : issuedTree G a₀ d c Q ξ)
    (h : exactProjections V a₀.ext R ξ P Q (a₀.emb.j ξ) (a₀.emb.j P) (a₀.emb.j Q)) :
    signedPlayCoverage G a₀ d c R ξ P Q := by
  constructor
  · intro x y a b
    rw [u.criterion,v.criterion]
    exact ⟨h.disjoint x y a b,fun n => (h.covers x y a b).resolve_right n⟩
  intro x y a b
  exact ⟨(u.criterion _ _).trans ((ordinalProjection.absolute a₀.emb a b).trans (h.positive _ _ a b)),
    (v.criterion _ _).trans ((ordinalProjection.absolute a₀.emb a b).trans (h.negative _ _ a b))⟩


end IU13B2.Dyadic.InternalTree.Loom
