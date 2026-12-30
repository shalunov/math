import SharpActualEMRepeatedSlice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B i j U W O Q C E S D F T K d e b : V.obj}

/-- Slice equality is equivalent to full truth agreement on K. -/
theorem sharp_actual_em_slice_iff (f : sharpEMCutFrame V B i U O C E S)
    (h : sharpEMCutFrame V B j W Q D F T) (ku : V.sub K U) (kw : V.sub K W) :
    (∃ d, sharpEMCutSlice V B K i d ∧ sharpEMCutSlice V B K j d) ↔
      ∀ c a, V.mem c C → V.Map a V.omega K → (V.atPair S c a ↔ V.atPair T c a) := by
  constructor
  · rintro ⟨_,q,r⟩
    exact sharp_actual_em_slice_agreement f h q r
  intro agree
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  have eq := (sharp_actual_em_internal_frame_codes G f.2).trans (sharp_actual_em_internal_frame_codes G h.2).symm
  subst D
  obtain ⟨A,a⟩ := V.map_space V.omega K
  obtain ⟨d,r⟩ := V.relate C A (V.env S) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  refine ⟨d,⟨_,_,_,_,_,_,f,ku,a,r⟩,_,_,_,_,_,_,h,kw,a,r.1,fun c g cc ga => ?_⟩
  exact (r.2 _ _ cc ga).trans (agree _ _ cc ((a _).mp ga))

def sharpEMSliceMatch (V : ZFCModel.{0}) (B i j : V.obj) :=
  ∀ b K, V.mem b i → relativeLast V (sharpMarkedDefBase V B) b K →
    ∃ d, sharpEMCutSlice V B K i d ∧ sharpEMCutSlice V B K j d

/-- Each full assignment has a substitute in a single earlier marked
level for this internal root. Both readings use the same substitute. -/
theorem sharp_actual_em_slice_limit (f : sharpEMCutFrame V B i U O C E S)
    (h : sharpEMCutFrame V B j W Q D F T) (ij : V.mem i j)
    (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) :
    sharpEMSliceMatch V B i j ↔
      ∀ c a, V.mem c C → V.mem a E → (V.atPair S c a ↔ V.atPair T c a) := by
  have uw := sharp_actual_em_cut_sub f h ij
  have earlier (b K : V.obj) (bi : V.mem b i)
      (l : relativeLast V (sharpMarkedDefBase V B) b K) : V.sub K U :=
    (sharp_actual_em_canonical_initial f.1.1 f.1.2 (ord_mem f.1.1 bi) (.inr bi) l).1
  constructor
  · intro match' c a cc ae
    have am := (sharp_actual_em_cut_stock f a).mp ae
    obtain ⟨G⟩ := sharp_actual_em_decoder V
    have gc : V.mem c G.C := sharp_actual_em_internal_frame_codes G f.2 ▸ cc
    obtain ⟨n,nw,nr⟩ := sharp_actual_em_internal_prefix_decoder G gc
    obtain ⟨b,K,g,bi,l,gm,same⟩ := sharp_actual_em_internal_assignment_bound
      f.1.1 lim (sharp_actual_em_order_last f.1.2) am nw
    obtain ⟨_,left,right⟩ := match' b K bi l
    have gu := sharp_em_map_widen gm (earlier _ _ bi l)
    have eq := (nr _ _ _ _ _ f.2).2 a g am gu same
    have eq' := (nr _ _ _ _ _ h.2).2 a g (sharp_em_map_widen am uw) (sharp_em_map_widen gu uw) same
    exact eq.trans ((sharp_actual_em_slice_agreement f h left right c g cc gm).trans eq'.symm)
  · intro all b K bi l
    have ku := earlier _ _ bi l
    exact (sharp_actual_em_slice_iff f h ku (fun x xk => uw _ (ku x xk))).mpr
      (fun c a cc am => all c a cc ((sharp_actual_em_cut_stock f a).mpr (sharp_em_map_widen am ku)))

end IU13B2.Dyadic.InternalTree.Loom
