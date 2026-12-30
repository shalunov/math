import B2ResponseRead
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

variable {G : SharpEMDecoder V} {A₀ B₀ : V.obj} {a₀ : actualAlphabet V δ}

def liveResponse (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (X γ H A j i τ W A₀ b β : V.obj) :=
  V.Ordinal β ∧ V.mem τ β ∧ V.mem β b ∧ V.mem (plusThree V β) j ∧
  ∃ R T U D U' D' U₀ D₀,
    firstTypeLevel V (replyType V) (playEnv V G.C A₀ τ) R β ∧
    playRow V G.C A₀ (V.app W τ) β (plusThree V β) U₀ D₀ R ∧
    playRow V G.C A (V.app H γ) j (plusThree V j) U D T ∧
    playRow V G.C A (V.app H γ) i (plusThree V i) U' D' T ∧
    ∀ u, V.mem u δ → ∃ κ N, V.mem u κ ∧ V.mem κ δ ∧ V.Card κ ∧ V.mem N (V.app a.H δ) ∧
      namedClipping G a.H δ X (V.app H γ) T κ N ∧
      namedReads G a.H δ X κ j i U D U' D' N ∧ replyReads G a.H δ X κ β U₀ D₀ N

theorem arenaRanks.reply (p : arenaRanks G δ X γ H A j i τ W A₀ B₀ b)
    (a : Inaccessible V δ)
    (r : rowSystem G a₀ d X γ H A j i (plusThree V j) (plusThree V i)) :
    ∃ β, liveResponse G a₀ X γ H A j i τ W A₀ b β := by
  obtain ⟨T,U,D,U',D',_,_,l,m,_,_,_,w⟩ := r
  obtain ⟨β,R,U₀,D₀,o,x,u,h,f,n,y⟩ := p.shrink l
  refine ⟨β,o,x,u,h,R,T,U,D,U',D',U₀,D₀,f,n,l,m,?_⟩
  intro v z
  obtain ⟨κ,_,_,N,g,k,e,_,_,d',_,c,q,_⟩ := w v z
  exact ⟨κ,N,g,k,e,d',c,q,p.read a a₀.levelsOk n y k c⟩


end IU13B2.Dyadic.InternalTree.Loom
