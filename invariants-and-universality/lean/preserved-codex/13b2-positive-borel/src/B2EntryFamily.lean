import B2EntryOffer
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

def nodeFamily (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d c X ξ τ W A₀ β : V.obj) :=
  ∀ x y n' f', a.ext.mem n' a.ext.omega → a.ext.Map f' n' (a.emb.j ξ) →
    sectionEntry a.ext (a.emb.j X) x y n' f' →
    ∃ n u v f, entryBack a.emb ξ X x y n' f' n u v f ∧
      minusMoves G a d (V.ordered X f) τ W A₀ β ∧ activeOffer G a d X f n u v β c

theorem prefixRanks.nodes (p : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Inaccessible V δ) (s : entrySymbol G c) (q : cofinalSystems a₀ d)
    (o : V.Ordinal β) (t : V.mem τ β) :
    nodeFamily G a₀ d c X ξ τ W A₀ β := by
  intro x y n' f' m w e
  obtain ⟨n,u,v,f,h⟩ := entryBack.make m w e
  have z := p.1
  have a : playBase G δ (V.ordered X f) τ W A₀ :=
    ⟨z.rank,z.lower,z.woodin,p.2 _ _ h.1 h.2.1,z.inputs⟩
  have k := a.stretch l q o t
  exact ⟨n,u,v,f,h,k,h.offer l s k z.woodin z.rank z.lower⟩

def treeOpening (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d c X ξ : V.obj) :=
  ∃ γ H A j i τ W A₀ B₀ b β, prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b ∧
    rowSystem G a d X γ H A j i (V.succ j) (V.succ i) ∧
    rowSystem G a d X γ H A j i (plusThree V j) (plusThree V i) ∧
    minusMoves G a d X γ H A j ∧
    liveResponse G a X γ H A j i τ W A₀ b β ∧
    nodeFamily G a d c X ξ τ W A₀ β

theorem treeOpening.make (x : allLiteralTails V) (l : Inaccessible V δ)
    (s : entrySymbol G c) (q : cofinalSystems a₀ d) (X ξ : V.obj) :
    treeOpening G a₀ d c X ξ := by
  obtain ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,p⟩ := prefixRanks.make G x l.1.1 X ξ
  have r := p.1.large
  obtain ⟨o,_,m,_,_,_,_,_,_,_,u,v⟩ := r.matching
  have s₀ := r.system l q u
  have s₁ := r.system l q v
  have base : playBase G δ X γ H A := ⟨r.bound,r.height,r.large,r.tree,r.parameters⟩
  obtain ⟨β,h⟩ := p.1.reply l s₁
  exact ⟨γ,H,A,j,i,τ,W,A₀,B₀,b,β,p,s₀,s₁,base.stretch l q o m,h,p.nodes l s q h.1 h.2.1⟩


end IU13B2.Dyadic.InternalTree.Loom
