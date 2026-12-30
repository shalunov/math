import B2ShortFrames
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

theorem internalBlock.good (h : internalBlock V B γ J f) (b : V.sub B γ) :
    sharpEMCompatibility V (V.adjoin B γ) (fun i => V.mem i J) := by
  refine ⟨h.2.2.1,?_⟩
  intro j p U O C E S fr i q n nw z t a e x y xm ym v
  obtain ⟨tr,_,sub⟩ := h.frame p b (sharp_actual_em_order_last fr.1.2)
  have tuple (F) (l : sharpEMFrameLater V U (fun x => V.mem x J ∧ V.mem x j) i n F) :
      markedTuple V J i n F :=
    ⟨⟨l.1.1,fun _ u => ⟨(l.2.1 _ u).1.1,(l.1.2 _ u).2⟩⟩,fun _ u => (l.2.1 _ u).2,l.2.2⟩
  exact tupleAssignment.insert_mark fr.2 tr (h.2.1 _ q.1).2.1 (sub _ (h.2.1 _ p).2.1)
    a.1 e.1 (h.2.2.2 j p _ _ _ _ _ fr i q.1 n nw z t (tuple z a) (tuple t e))
      x y ⟨xm,ym,v⟩

theorem internalBlock.good_at (h : internalBlock V B γ J f) (b : V.sub B γ) (v : V.mem j J)
    (l : relativeLast V (sharpMarkedDefBase V (V.adjoin B γ)) j U) :
    goodAt V (fun x => V.mem x U) (fun x => V.mem x J ∧ V.mem x j)
      (fun x => x = V.adjoin B γ) := by
  obtain ⟨_,mu,sub⟩ := h.frame v b l
  obtain ⟨O,C,E,S,q,_⟩ := sharp_actual_em_cut_frame (h.2.1 _ v).1 l
  exact sharp_actual_em_frame_good_at q.2 mu (fun _ z => sub _ z.2)
    (fun _ z _ e => sub _ ((h.2.1 _ v).1.1 _ z.2 _ e)) ((h.good b).2 _ v _ _ _ _ _ q)

end IU13B2.Dyadic.InternalTree.Loom
