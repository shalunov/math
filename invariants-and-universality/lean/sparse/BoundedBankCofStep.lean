module
public import ActualReadoutDominanceExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTail MenuTheorem OpenReceiver.Bank IU.ValencyUpper
open CompleteBody
noncomputable section
variable {P : Palette.{u}} {κ m b k c : Cardinal.{u}}

abbrev Below := {d : BridgePacket.Tail κ k // d.val.value < b}

theorem from_choiceBound (hP : PaletteBounded P m) (hM : ℵ₀ ≤ m) (hm : m < k) (hk : k < b)
    (hb : b < κ) (hc : k ≤ c) (hI : Cardinal.mk (Below (κ:=κ) (k:=k) (b:=b)) ≤ m)
    (hpow : c ^ m = c)
    (hN : ∀ d : Below (κ:=κ) (k:=k) (b:=b),
      Order.cof (Menu (Packet P κ m d.val.val.value) d.val.val.value) ≤ c) :
    Order.cof (Packet P κ m b) ≤ c := by
  classical
  let I := Below (κ:=κ) (k:=k) (b:=b)
  let hC (d : I) := (orderCof_le_iff_cofinalAt c).mp (hN d)
  let C (d : I) := (hC d).choose
  let X := ∀ d : I, C d
  have hMax : ℵ₀ ≤ c := hM.trans (hm.le.trans hc)
  have hX : Cardinal.mk X ≤ c := by
    have hBound (d : I) : Cardinal.mk (C d) ≤ c := (hC d).choose_spec.1
    rw [Cardinal.mk_pi]
    refine (Cardinal.prod_le_prod _ _ hBound).trans ?_
    rw [Cardinal.prod_const' _ _]
    exact (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hMax).ne.symm hI).trans_eq hpow
  let a (x : X) : ProductAt P κ m k := fun d =>
    if h : d.val.value < b then (x ⟨d,h⟩).val else empty d.val.value
  let M (x : X) := BridgePacket.fromMenuProduct (sourceTwoLe hM) hm (hM.trans hm.le) (hk.trans hb) (a x)
  let s := DegreeCode.encode κ k (hk.trans hb)
  have hs : ℵ₀ ≤ s.value := (hM.trans hm.le).trans_eq (DegreeCode.value_encode κ k _).symm
  let R (x : X) := (M x).receiveList s (sourceTwoLe hM) hP (hm.trans hk) (hM.trans (hm.le.trans hk.le))
  have hR (x : X) : Cardinal.mk (R x) ≤ c :=
    ((M x).receiveList_size s (sourceTwoLe hM) hP (hm.trans hk) (hM.trans (hm.le.trans hk.le)) hs).trans
      ((DegreeCode.value_encode κ k _).trans_le hc)
  let out (p : Σ x : X, R x) : Packet P κ m b := p.2.val
  apply (orderCof_le_iff_cofinalAt c).mpr
  refine ⟨Set.range out,Cardinal.mk_range_le.trans (PacketTheorem.sigma_card_le hMax hX hR),?_⟩
  intro A
  have hA (t : A.tags) : Cardinal.mk (A.sys.members t) ≤ m := palette_packet_size hP A t
  have pick (d : I) : ∃ v : C d, sourceMenus A hM hm hk hb hA d.val ≤ v.val := by
    obtain ⟨v,hv,hD⟩ := (hC d).choose_spec.2 (sourceMenus A hM hm hk hb hA d.val)
    exact ⟨⟨v,hv⟩,hD⟩
  let v (d : I) : C d := (pick d).choose
  have hFit (d : BridgePacket.Tail κ k) (hd : d.val.value < b) :
      sourceMenus A hM hm hk hb hA d ≤ a v d := by
    simpa only [a, dite_eq_left hd] using (pick ⟨d,hd⟩).choose_spec
  let e := fullPacketMap A hM hm hk hb hA (a v) hFit
  obtain ⟨ctx,hp,ht⟩ := contextual_readback A hM hm hk hb hA (a v) hFit
  obtain ⟨B,hB,hLE⟩ := (M v).packet_le_receiveList A e
    (fullPacketMap_onto A hM hm hk hb hA (a v) hFit) s ctx hp ht (sourceTwoLe hM) hP
    (hm.trans hk) (hM.trans (hm.le.trans hk.le))
    (fun _ h => fullPacketMap_degree A hM hm hk hb hA (a v) hFit h)
    (fun _ h hd => fullPacketMap_star A hM hm hk hb hA (a v) hFit h hd)
  exact ⟨B,⟨⟨v,⟨B,hB⟩⟩,rfl⟩,hLE⟩

#print axioms from_choiceBound
end
end IU.Root.BlockIncidence.WholeStar.Body
