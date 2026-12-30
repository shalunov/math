import B2PlayedAt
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

def minusPair (G : SharpEMDecoder V) (L δ X τ W A β T U D H U' D' H' : V.obj) :=
  playRow V G.C A (V.app W τ) β (V.succ β) U D T ∧
    typeDiagram G δ L X U D H ∧
    (∀ κ N, V.mem κ δ → namedClipping G L δ X (V.app W τ) T κ N →
      replyReads G L δ X κ β U D N) ∧
    (∃ R, levels V β R ∧ U' = V.app R β) ∧ V.mem U' U ∧ V.sub U' U ∧
    typeDiagram G δ L X U' D' H'

theorem playBase.minus (h : playBase G δ X τ W A)
    (l : Inaccessible V δ) (v : levels V δ L) (o : V.Ordinal β) (m : V.mem τ β) :
    ∃ T U D H U' D' H', minusPair G L δ X τ W A β T U D H U' D' H' := by
  obtain ⟨B,p⟩ := fullBox.make V G.C A
  obtain ⟨T,_,r⟩ := rankTape.make G p (ordinal_succ_native o) β
  obtain ⟨U,D,q⟩ := r.frame (ordinal_succ_native o) (at_top _ _) h.stages m
  obtain ⟨H,a,s⟩ := h.expose l v q
  obtain ⟨R,u⟩ := levels.exists_of_ordinal o
  have x : V.mem X (V.app R β) := by
    apply u.mono o (at_top _ _) m
    rw [u.agree h.stages o (below_top m) (at_top _ _)]
    exact h.parameter
  obtain ⟨D',H',y⟩ := typeDiagram.prepare G l v o (o.1 _ m _ h.large) u x
  refine ⟨T,U,D,H,_,D',H',q,a,s,⟨R,u,rfl⟩,?_,?_,y⟩
  · obtain ⟨F,z,rfl⟩ := q.localRank
    rw [← z.agree u q.height (below_top (at_top _ _)) (at_top _ _)]
    exact column_level z (at_top _ _)
  obtain ⟨F,z,rfl⟩ := q.localRank
  rw [← z.agree u q.height (below_top (at_top _ _)) (at_top _ _)]
  exact z.mono q.height (at_top _ _) (at_top _ _)


end IU13B2.Dyadic.InternalTree.Loom
