import B2NodeTag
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
variable {x' y' : a₀.ext.obj}

def branchOffers (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ β τ W A : V.obj) (x y : a.ext.obj) :=
  ∃ r, a.ext.Map r a.ext.omega (a.emb.j ξ) ∧
    ∀ n', a.ext.mem n' a.ext.omega →
      ∃ n u v f, a.ext.sub (a.emb.j f) r ∧
        entryBack a.emb ξ X x y n' (a.emb.j f) n u v f ∧
        taggedNode G a d X c f n u v β τ W A n'

theorem prefixRanks.branch (p : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s : entrySymbol G c) (q : cofinalSystems a₀ d)
    (r : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal β) (t : V.mem τ β)
    (h : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) x' y') :
    branchOffers G a₀ d c X ξ β τ W A₀ x' y' := by
  obtain ⟨f,m,g⟩ := h
  refine ⟨f,m,?_⟩
  intro n' z
  obtain ⟨w,k,u,e⟩ := g n' z
  obtain ⟨n,a,v,b',j₀,m₀,_⟩ := p.nodes l.1 s q o t _ _ _ _ z k e
  have late := j₀.late l s r m₀ p.1.woodin p.1.rank p.1.lower
  have tag := late.tag j₀ l.1
  have eq := j₀.2.2.2.2.2.1
  subst w
  exact ⟨n,a,v,b',u,j₀,tag⟩

def issuedTree (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ : V.obj) :=
  ∃ γ H A j i τ W A₀ B₀ b β, prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b ∧
    rowSystem G a d X γ H A j i (V.succ j) (V.succ i) ∧
    minusMoves G a d X γ H A j ∧
    liveResponse G a X γ H A j i τ W A₀ b β ∧
    ∀ x y, ordinalProjection a.ext (a.emb.j ξ) (a.emb.j X) x y →
      branchOffers G a d c X ξ β τ W A₀ x y ∧
      ∀ v, V.Ordinal v → V.mem τ v → branchOffers G a d c X ξ v τ W A₀ x y

theorem issuedTree.make (v : allLiteralTails V) (l : Woodin V δ)
    (s : entrySymbol G c) (q : cofinalSystems a₀ d)
    (r : lengthRead V δ (V.app a₀.H δ) d) (X ξ : V.obj) : issuedTree G a₀ d c X ξ := by
  obtain ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,β,p,m,_,g,k,_⟩ := treeOpening.make v l.1 s q X ξ
  exact ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,β,p,m,g,k,
    fun _ _ h => ⟨p.branch l s q r k.1 k.2.1 h,fun _ o t => p.branch l s q r o t h⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
