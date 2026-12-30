import B2ShortCompare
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

theorem internalBlock.lower (h : internalBlock V B γ J f) (a : V.mem i J) (b : V.mem i' J) :
    ∃ m, V.mem m J ∧ V.sub m i ∧ V.sub m i' := by
  have o := (h.2.1 _ a).1
  rcases ord_compare o (h.2.1 _ b).1 with l|l
  · exact ⟨_,b,l,fun _ v => v⟩
  exact ⟨_,a,fun _ v => v,(h.2.1 _ b).1.1 _ l⟩

theorem internalBlock.higher (h : internalBlock V B γ J f) (a : V.mem i J) (b : V.mem i' J) :
    ∃ k, V.mem k J ∧ V.mem i k ∧ V.mem i' k := by
  rcases ord_compare (h.2.1 _ a).1 (h.2.1 _ b).1 with l|l
  · obtain ⟨k,c,d⟩ := h.later a
    have w := (ord_compare (h.2.1 _ b).1 (h.2.1 _ c).1).resolve_left (fun z => not_self (l _ (z _ d)))
    exact ⟨k,c,d,w⟩
  obtain ⟨k,c,d⟩ := h.later b
  exact ⟨k,c,(h.2.1 _ c).1.1 _ d _ l,d⟩

theorem shortPlace.widen (p : shortPlace V X J i j H) (h : internalBlock V B γ J f)
    (v : V.mem m J) (a : V.sub m i) (w : V.mem k J) (b : V.mem j k) :
    shortPlace V X J m k H := by
  have s := (h.2.1 _ w).1.1 _ b
  have o := (h.2.1 _ p.top).1
  have d := (ord_compare (h.2.1 _ v).1 o).resolve_left (fun l => not_self (a _ (l _ p.high)))
  exact ⟨v,w,s _ d,p.map,p.order,fun x l => ⟨fun e => (p.inside x l).1 (a _ e),s _ (p.inside x l).2⟩⟩

theorem shortReading.lift (r : shortReading V B γ X H j U L K E D Q)
    (h : internalBlock V B γ J f) (a : V.mem j J) (b : V.mem k J) (l : V.mem j k)
    (fr : sharpEMCutFrame V (V.adjoin B γ) k W P N F Z)
    (t : V.mem x E) (c₀ : V.mem c K) :
    V.Map x V.omega W ∧ (V.atPair D c x ↔ V.atPair Z c x) := by
  have s := sharp_marked_last_monotone r.fr.1.1 fr.1.1 (sharp_actual_em_order_last r.fr.1.2)
    (sharp_actual_em_order_last fr.1.2) (.inr l)
  have m := (r.full x).mp t
  exact ⟨⟨m.1,fun _ w => ⟨s _ (m.2 _ w).1,(m.2 _ w).2⟩⟩,
    h.2.2.1 j k a b l _ _ _ _ _ _ _ _ _ _ r.fr fr c x c₀ t⟩

end IU13B2.Dyadic.InternalTree.Loom
