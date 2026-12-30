import B2LocalHeights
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

variable {G : SharpEMDecoder V}

structure originalPair (G : SharpEMDecoder V) (δ X γ H A j i : V.obj) : Prop where
  bound : V.Ordinal γ
  height : levels V γ H
  large : V.mem δ γ
  tree : V.mem X (V.app H γ)
  parameters : ∀ z, V.mem z A ↔ V.Map z V.omega (V.app H γ)
  chosen : leastPlayPair V (playEnv V G.C A γ) j i

theorem originalPair.make (G : SharpEMDecoder V) (t : allLiteralTails V)
    (o : V.Ordinal δ) (X : V.obj) :
    ∃ y γ H A j i, V.Ordinal y ∧ V.mem δ y ∧ playCap V y γ ∧
      V.mem X (V.app H y) ∧ originalPair G δ X γ H A j i := by
  obtain ⟨y,F,u,d,h,x⟩ := contains_issued_parameter o X
  obtain ⟨γ,v⟩ := playCap.make t u
  obtain ⟨H,l⟩ := levels.exists_of_ordinal v.1
  have xy : V.mem X (V.app H y) := by
    rw [l.agree h v.1 (below_top v.2.1) (at_top _ _)]
    exact x
  obtain ⟨A,_,_,_,_,_,fr,_⟩ := sharp_actual_em_literal_frame_rows G (V.app H γ) V.empty
  obtain ⟨j,i,r⟩ := localPlayPair.exists_pair G A t v.1
  obtain ⟨a,b,s⟩ := r.least
  refine ⟨y,γ,H,A,a,b,u,d,v,xy,v.1,l,v.1.1 _ v.2.1 _ d,
    l.mono v.1 (at_top _ _) v.2.1 _ xy,?_,s⟩
  obtain ⟨J',_,_,p,_,e,_⟩ := fr
  exact e.symm ▸ p

def alignedRows (V : ZFCModel.{0}) (K A B j i b b' : V.obj) :=
  ∃ T U D U' D', playRow V K A B j b U D T ∧ playRow V K A B i b' U' D' T ∧
    matchTruth V K B j i U D U' D'

theorem originalPair.matching (p : originalPair G δ X γ H A j i) :
    V.Ordinal j ∧ V.Ordinal i ∧ V.mem γ j ∧ V.mem j i ∧ V.mem (plusThree V j) i ∧
      ∃ b b', playCap V j b ∧ playCap V i b' ∧
        alignedRows V G.C A (V.app H γ) j i b b' ∧
        alignedRows V G.C A (V.app H γ) j i (V.succ j) (V.succ i) ∧
        alignedRows V G.C A (V.app H γ) j i (plusThree V j) (plusThree V i) := by
  obtain ⟨r,s,k,w,q,b,b',l,m,a,u,v⟩ := p.chosen.1.heights p.height
  exact ⟨r,s,k,w,q,b,b',l,m,a.read p.parameters,u.read p.parameters,v.read p.parameters⟩


end IU13B2.Dyadic.InternalTree.Loom
