import B2LocalTriple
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

theorem playType.fills (G : SharpEMDecoder V) (A γ : V.obj) (t : allLiteralTails V) :
    ∃ U, ∀ i, V.Ordinal i → V.mem γ i →
      ∃ T, V.mem T U ∧ playType V (playEnv V G.C A γ) T i := by
  obtain ⟨B,h⟩ := fullBox.make V G.C A
  obtain ⟨D,d₁⟩ := fullBox.make V (V.power B) (V.power B)
  obtain ⟨U,d₀⟩ := fullBox.make V (V.power B) D
  refine ⟨U,?_⟩
  intro i oi gi
  obtain ⟨b,p⟩ := playCap.make t oi
  obtain ⟨T₀,m₀,h₀⟩ := rankTape.make G h p.1 i
  obtain ⟨T₁,m₁,h₁⟩ := rankTape.make G h (ordinal_succ_native oi) i
  obtain ⟨T₃,m₃,h₃⟩ := rankTape.make G h
    (ordinal_succ_native (ordinal_succ_native (ordinal_succ_native oi))) i
  exact ⟨_,d₀.pair m₀ (d₁.pair m₁ m₃),oi,gi,b,_,_,_,T₀,T₁,T₃,_,p,rfl,rfl,rfl,
    rfl,rfl,h₀,h₁,h₃⟩

def localPlayPair (V : ZFCModel.{0}) (s : Nat → V.obj) (j i : V.obj) :=
  V.mem j i ∧ (∃ b, playCap V j b ∧ V.mem b (V.succ i)) ∧
    ∃ T, playType V s T j ∧ playType V s T i

theorem localPlayPair.exists_pair (G : SharpEMDecoder V) (A : V.obj)
    (t : allLiteralTails V) (o : V.Ordinal γ) :
    ∃ j i, localPlayPair V (playEnv V G.C A γ) j i := by
  obtain ⟨U,h⟩ := playType.fills G A γ t
  obtain ⟨j,i,T,m,_,_,l,u,n⟩ := (playType.definable V).repeat_high
    (s := playEnv V G.C A γ) (fun _ _ k => k.1) U t o h
  refine ⟨j,i,m,?_,T,l.1,u⟩
  obtain ⟨b,bj⟩ := playCap.make t l.1.1
  refine ⟨b,bj,?_⟩
  rcases ord_trichotomy_native bj.1 u.1 with w|w|w
  · exact (V.mem_succ _ _).mpr (.inr w)
  · exact (V.mem_succ _ _).mpr (.inl w)
  exact (n (bj.2.2.2 _ w m)).elim


end IU13B2.Dyadic.InternalTree.Loom
