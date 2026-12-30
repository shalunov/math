import B2TypeCollection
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

variable {L₀ : (Nat → V.obj) → V.obj → V.obj → Prop}

theorem definableTypes.repeat_high (h : definableTypes V L₀)
    (a : ∀ T i, L₀ s T i → V.Ordinal i) (U : V.obj)
    (t : allLiteralTails V) (o : V.Ordinal γ)
    (fills : ∀ i, V.Ordinal i → V.mem γ i → ∃ T, V.mem T U ∧ L₀ s T i) :
    ∃ j i T, V.mem j i ∧ V.mem γ i ∧ V.mem T U ∧
      firstTypeLevel V L₀ s T j ∧ L₀ s T i ∧ (¬ ∃ e, V.mem e i ∧ i = V.succ e) := by
  obtain ⟨b,u,r⟩ := h.bound a U
  obtain ⟨y,H,oy,gy,l,by'⟩ := contains_issued_parameter o b
  have yb := ordinal_in_actual_rank oy l (at_top _ _) u by'
  obtain ⟨i,oi,yi,_,n⟩ := t.play_limit oy
  have gi := oi.1 _ yi _ gy
  obtain ⟨T,TU,ti⟩ := fills i oi gi
  obtain ⟨j,jb,p⟩ := r T TU ⟨i,ti⟩
  exact ⟨j,i,T,oi.1 _ yi _ (oy.1 _ yb _ jb),gi,TU,p,ti,n⟩


end IU13B2.Dyadic.InternalTree.Loom
