import SharpActualEMFrameReader
import SharpActualEMClassOrder
import SharpActualEMCanonicalModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ σ τ i a W U g Fixed Key Words Z α Y L R O T : V.obj}
  {G : SharpEMDecoder V}

/-- The displayed Theory is the *given* diagram, at every internal
code and word. The register conclusions and the diagram use one hull,
one collapse and one fixed image of the named and moving seed. -/
def sharpEMWordCollapse (G : SharpEMDecoder V) (B γ U O Z Words α Theory T : V.obj) : Prop :=
  sharpEMClassOrder V B U O ∧
  ∃ E D I S R W H P Plus F E' D' I' S' R' W' Stock J,
    SharpEMRealized G U B O γ Z E D I S R W H P Plus T F E' D' I' S' R' W' Stock J ∧
    V.Rel G.C Words Theory (fun c w => V.atPair S c (V.app α w)) ∧
    V.Rel G.C Words Theory (fun c w => V.atPair S' c (V.app J (V.app α w))) ∧
    ∀ N Codes Ops OpStock Default, V.Ordinal N → V.Map Codes N G.C →
      V.Map Ops N OpStock → V.mem Default Z →
      (∀ j, V.mem j N → ∃ K, sharpTermTaggedWord V K j Z ∧ V.Map (V.app Ops j) V.omega K) →
      sharpEMRegisterImages G U O H F Z P Plus T D' R' N Codes Ops Default

theorem sharp_actual_em_word_collapse (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (bg : V.sub B γ) (tr : V.isTrans U) (c : sharpEMClassOrder V B U O)
    (zu : V.sub Z U) (m : SharpEMMount V V.omega g γ B Fixed Key Words Z α Y)
    (sec : ∃ C E S, sharpEMTicketFrame V B U C E S ∧ (V.Map α Words Y ∧ sharpEMWordSection V C Words S α L)) :
    ∃ T, V.isTrans T ∧ V.mem B T ∧ V.mem γ T ∧ sharpEMWordCollapse G B γ U O Z Words α L T := by
  have wo := sharp_actual_em_class_minima c
  have named (x : V.obj) (hx : V.mem x (V.succ γ) ∨ x = B) :=
    (m.seed x).mpr (.inl ((m.names _).mpr hx))
  have gz : V.sub γ Z := fun x xg => named x (.inl ((V.mem_succ _ _).mpr (.inl xg)))
  have bz := named γ (.inl ((V.mem_succ _ _).mpr (.inr rfl)))
  have az := named B (.inr rfl)
  obtain ⟨E,D,I,S,R,W,H,P,Plus,T,F,E',D',I',S',R',W',Stock,J,q⟩ :=
    sharp_actual_em_realized_collapse G tr wo og bg zu gz bz az
  obtain ⟨_,_,_,frame,_,d⟩ := sec
  obtain ⟨rfl,read⟩ := (show G.C = _ ∧ _ from
    And.intro (sharp_actual_em_frame_reader frame q.old).1.symm (sharp_actual_em_frame_reader frame q.old).2)
  have mapped (w : V.obj) (ww : V.mem w Words) : V.Map (V.app α w) V.omega Z :=
    (m.full _).mpr ⟨w,ww,rfl⟩
  have old : V.Rel G.C Words L (fun c w => V.atPair S c (V.app α w)) :=
    ⟨d.1,fun c w cc ww => (d.2 _ _ cc ww).trans (read _ _ cc (sharp_em_map_widen (mapped w ww) zu))⟩
  have new : V.Rel G.C Words L (fun c w => V.atPair S' c (V.app J (V.app α w))) :=
    ⟨old.1,fun c w cc ww => (old.2 _ _ cc ww).trans
      (q.truth _ _ cc ((q.stock _).mpr (sharp_em_map_widen (mapped w ww) q.hull.seed)))⟩
  exact ⟨T,q.trans,q.inside.2,q.inside.1,c,E,D,I,S,R,W,H,P,Plus,F,E',D',I',S',R',W',Stock,J,
    q,old,new,fun _ _ _ _ _ on codes ops dz legal => sharp_actual_em_register_moves q wo on codes ops dz legal⟩

theorem sharp_actual_em_word_models (G : SharpEMDecoder V)
    (h : sharpEMWordRows V B γ σ τ L R i a W U g Fixed Key Words Z α Y) :
    ∃ O O' T T', sharpEMCanonicalAt V B a W O ∧
      V.isTrans T ∧ V.mem B T ∧ V.mem γ T ∧ V.isTrans T' ∧ V.mem B T' ∧ V.mem γ T' ∧
      sharpEMWordCollapse G B γ W O Z Words α L T ∧
      sharpEMWordCollapse G B γ U O' Z Words α R T' ∧
      sharpEMCanonicalModel G a W B O γ V.omega g T L ∧
      ∀ x y, V.mem x W → V.mem y W → V.mem x U → V.mem y U → (V.atPair O x y ↔ V.atPair O' x y) := by
  obtain ⟨⟨og,bg,⟨O,_,_,_,frame,q,_⟩,⟨tr,_,_,sub⟩,_⟩,lim,wa,zw,zu,⟨_,m⟩,left,right⟩ := h
  obtain ⟨oa,canon⟩ := frame.1
  have level := sharp_actual_em_order_last canon
  have cw : sharpEMClassOrder V B W O := ⟨a,W,oa,canon,fun _ h => h⟩
  have gw := (pair_domain q.1 q.2.2.1).2
  have ga : V.mem γ a := by
    obtain ⟨F,hist,last⟩ := level
    exact ((sharp_actual_em_history_stages oa hist _ ((V.mem_succ _ _).mpr (.inr rfl)) _ last).2.2 _ og).mp gw
  obtain ⟨tw,_,_,_⟩ := sharp_actual_em_history_mark bg oa ga level
  obtain ⟨O',cu⟩ := sharp_actual_em_class_order sub
  obtain ⟨T,tt,bt,gt,k⟩ := sharp_actual_em_word_collapse G og bg tw cw zw m left
  obtain ⟨T',tt',bt',gt',k'⟩ := sharp_actual_em_word_collapse G og bg tr cu zu m right
  refine ⟨O,O',T,T',canon,tt,bt,gt,tt',bt',gt',k,k',?_,sharp_actual_em_class_order_agree cw cu⟩
  obtain ⟨_,E,D,I,S,R₀,W₀,H,P,Plus,F,E',D',I',S',R',W',Y',J,real,old,new,moves⟩ := k
  refine ⟨canon,Fixed,Key,Words,Z,α,Y,E,D,I,S,R₀,W₀,H,P,Plus,F,E',D',I',S',R',W',Y',J,
    m,real,old,new,moves,fun _ _ => ?_⟩
  obtain ⟨v,p,k,prod,stock,syn,uniform⟩ := sharp_actual_em_limit_mount V B
  obtain ⟨vu,read⟩ := uniform a γ W oa lim wa ga bg level
  have az := (m.seed _).mpr (.inl ((m.names _).mpr (.inr rfl)))
  obtain ⟨k',syn',kw⟩ := sharp_actual_em_limit_rank oa lim level (syn.omega ▸ vu 1) prod stock syn
  exact ⟨v,p,k',prod,stock,syn',kw,vu,
    read G O Z E D I S R₀ W₀ H P Plus T F E' D' I' S' R' W' Y' J real az⟩
end IU13B2.Dyadic.InternalTree.Loom
