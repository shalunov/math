import B2ForcedGameInputs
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

theorem internalBlock.later (h : internalBlock V B γ J f) (x : V.mem i J) :
    ∃ j, V.mem j J ∧ V.mem i j := by
  obtain ⟨n,w,rfl⟩ := h.1.2.1 i x
  exact ⟨_,(h.1.1.2 _ (next_index_inside w)).1,
    h.1.2.2 _ _ w (next_index_inside w) ((V.mem_succ _ _).mpr (.inr rfl))⟩

theorem internalBlock.zero_gap (h : internalBlock V B γ J f) (x : V.mem i J) :
    ¬∃ z, V.mem z i ∧ i = V.succ z := by
  obtain ⟨j,y,e⟩ := h.later x
  have c : verticalClass V (V.adjoin B γ) (fun z => V.mem z J) := h.2.2.1
  exact c.limit x y e (h.2.1 _ x).1 (h.2.1 _ y).1

theorem internalBlock.clear (h : internalBlock V B γ J f) (x : V.mem i J) :
    V.mem (V.succ γ) i := by
  obtain ⟨o,b,_⟩ := h.2.1 _ x
  rcases ord_compare (ordinal_succ_native (ord_mem o b)) o with r|r
  · exfalso
    refine h.zero_gap x ⟨γ,b,V.laws.ext _ _ fun t => ⟨r _,?_⟩⟩
    intro v
    exact ((V.mem_succ _ _).mp v).elim (o.1 _ b _) (fun y => y.symm ▸ b)
  exact r

theorem internalBlock.frame (h : internalBlock V B γ J f) (x : V.mem i J)
    (b : V.sub B γ) (l : relativeLast V (sharpMarkedDefBase V (V.adjoin B γ)) i U) :
    V.isTrans U ∧ V.mem (V.adjoin B γ) U ∧ V.sub i U := by
  have q : V.sub (V.adjoin B γ) (V.succ γ) := by
    intro t v
    exact (V.mem_succ _ _).mpr (((V.adjoin_iff _ _ _).mp v).imp (b _) id)
  obtain ⟨u,y,a,_⟩ := sharp_actual_em_history_mark q (h.2.1 _ x).1 (h.clear x) l
  exact ⟨u,y,a⟩

end IU13B2.Dyadic.InternalTree.Loom
