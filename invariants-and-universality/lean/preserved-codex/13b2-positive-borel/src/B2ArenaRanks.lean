import B2ResponseRows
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

variable {G : SharpEMDecoder V} {A₀ B₀ : V.obj}

structure arenaRanks (G : SharpEMDecoder V) (δ X γ H A j i τ W A₀ B₀ b : V.obj) : Prop where
  large : originalPair G δ X γ H A j i
  rank : V.Ordinal τ
  lower : levels V τ W
  woodin : V.mem δ τ
  parameter : V.mem X (V.app W τ)
  inputs : ∀ z, V.mem z A₀ ↔ V.Map z V.omega (V.app W τ)
  small : V.mem τ γ
  bound : replyBound V G.C A₀ τ B₀ b
  cap : V.mem b γ
  limit : ¬ ∃ e, V.mem e γ ∧ γ = V.succ e

theorem arenaRanks.make (G : SharpEMDecoder V) (t : allLiteralTails V)
    (o : V.Ordinal δ) (X : V.obj) :
    ∃ γ H A j i τ W A₀ B₀ b, arenaRanks G δ X γ H A j i τ W A₀ B₀ b := by
  obtain ⟨τ,W,y,d,w,x⟩ := contains_issued_parameter o X
  obtain ⟨A₀,_,_,_,_,_,fr,_⟩ := sharp_actual_em_literal_frame_rows G (V.app W τ) V.empty
  obtain ⟨B₀,b,h⟩ := replyBound.make V G.C A₀ τ
  obtain ⟨v,R,z,u,l,r⟩ := contains_issued_parameter y b
  have bv := ordinal_in_actual_rank z l (at_top _ _) h.2.1 r
  obtain ⟨γ,k⟩ := playCap.make t z
  have s := k.1.1 _ k.2.1 _ u
  obtain ⟨H,a⟩ := levels.exists_of_ordinal k.1
  obtain ⟨A,_,_,_,_,_,as',_⟩ := sharp_actual_em_literal_frame_rows G (V.app H γ) V.empty
  obtain ⟨j,i,r⟩ := localPlayPair.exists_pair G A t k.1
  obtain ⟨j',i',p⟩ := r.least
  refine ⟨γ,H,A,j',i',τ,W,A₀,B₀,b,⟨k.1,a,k.1.1 _ s _ d,?_,?_,p⟩,y,w,d,x,?_,s,h,
    k.1.1 _ k.2.1 _ bv,k.2.2.1⟩
  · apply a.mono k.1 (at_top _ _) s
    rw [a.agree w k.1 (below_top s) (at_top _ _)]
    exact x
  · obtain ⟨_,_,_,m,_,e,_⟩ := as'
    exact e.symm ▸ m
  obtain ⟨_,_,_,m,_,e,_⟩ := fr
  exact e.symm ▸ m


end IU13B2.Dyadic.InternalTree.Loom
