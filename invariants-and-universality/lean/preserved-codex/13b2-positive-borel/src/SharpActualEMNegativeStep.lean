import SharpActualEMNegativeGraph
import SharpActualEMEveryLength
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P : V.obj → Prop}
  {B γ i j v n s t U O C E S : V.obj}

/-- Definedness is compared in both directions. The selected values
need not be equal when a moving coordinate is changed. -/
def sharpEMNegativeAgreement (G : SharpEMDecoder V) (B i n U O S s t : V.obj) :=
  ∀ a b, V.Map a V.omega U → V.Map b V.omega U →
    (∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h)) →
    ∀ p d, V.mem p G.C → V.mem d G.C → V.atPair G.Bdy p d →
      ((∃ x, sharpEMLeastFailure V U O S d a x) ↔ ∃ y, sharpEMLeastFailure V U O S d b y)

theorem sharp_actual_em_negative_agreement (G : SharpEMDecoder V)
    (cut : sharpEMCutFrame V B j U O C E S)
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ x, P x → V.Ordinal x ∧ V.mem γ x) (pi : P i)
    (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U P i n s) (lt : sharpEMFrameLater V U P i n t) :
    sharpEMNegativeAgreement G B i n U O S s t ↔ sharpEMTupleAgreement V B i n U C S s t := by
  have ce := sharp_actual_em_internal_frame_codes G cut.2
  constructor
  · intro test a b am bm ab c cc
    apply Classical.byContradiction
    intro diff
    obtain ⟨p,d,g,h,y,f|f⟩ :=
      sharp_actual_em_tuple_failure G cut.2 og bg ord pi nw ls lt am bm ab cc diff
    · have gm := (sharp_actual_em_cut_stock cut _).mp f.ge
      have hm := (sharp_actual_em_cut_stock cut _).mp f.he
      have left := sharp_actual_em_negative_domain G cut f.root f.body f.edge gm
      have right := sharp_actual_em_negative_domain G cut f.root f.body f.edge hm
      exact left.mp ((test g h gm hm f.varies p d f.root f.body f.edge).mpr (right.mpr f.no)) f.yes
    · have hm := (sharp_actual_em_cut_stock cut _).mp f.ge
      have gm := (sharp_actual_em_cut_stock cut _).mp f.he
      have left := sharp_actual_em_negative_domain G cut f.root f.body f.edge gm
      have right := sharp_actual_em_negative_domain G cut f.root f.body f.edge hm
      have swap := sharp_actual_em_tuple_symm f.varies
      exact right.mp ((test g h gm hm swap p d f.root f.body f.edge).mp (left.mpr f.no)) f.yes
  · intro agree a b am bm ab p d pc dc pd
    exact (sharp_actual_em_negative_domain G cut pc dc pd am).trans
      ((not_congr (agree a b am bm ab p (ce.symm ▸ pc))).trans
        (sharp_actual_em_negative_domain G cut pc dc pd bm).symm)

def sharpEMNegativeStep (G : SharpEMDecoder V) (B U O S : V.obj) (J : V.obj → Prop) :=
  ∀ i, J i → ∀ n, V.mem n V.omega → ∀ s t,
    sharpEMFrameLater V U J i n s → sharpEMFrameLater V U J i n t →
    ∀ k, V.mem k n → V.mem (V.app t k) (V.app s k) →
    (∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h) →
    sharpEMNegativeAgreement G B i n U O S s t

theorem sharp_actual_em_negative_step (G : SharpEMDecoder V)
    (cut : sharpEMCutFrame V B j U O C E S)
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ x, P x → V.Ordinal x ∧ V.mem γ x) :
    sharpEMNegativeStep G B U O S P ↔ sharpEMFrameGood V B U C S P := by
  rw [sharp_actual_em_tuple_steps og bg ord]
  constructor
  · intro step i pi n nw s t ls lt k kn down rest
    exact (sharp_actual_em_negative_agreement G cut og bg ord pi nw ls lt).mp
      (step i pi n nw s t ls lt k kn down rest)
  · intro step i pi n nw s t ls lt k kn down rest
    exact (sharp_actual_em_negative_agreement G cut og bg ord pi nw ls lt).mpr
      (step i pi n nw s t ls lt k kn down rest)

/-- The first clause only asks for closure of the smaller carrier
under the larger cut's least counterexamples. The second clause only
tests definedness under one coordinate change. -/
def sharpEMNegativeTest (G : SharpEMDecoder V) (B : V.obj) (P : V.obj → Prop) :=
  (∀ i j, P i → P j → V.mem i j → ∀ K W O Q C E S D F T,
    sharpEMCutFrame V B i K O C E S → sharpEMCutFrame V B j W Q D F T →
      sharpEMNegativeClosed G K W Q T) ∧
  ∀ j, P j → ∀ U O C E S, sharpEMCutFrame V B j U O C E S →
    sharpEMNegativeStep G B U O S (fun i => P i ∧ V.mem i j)

theorem sharp_actual_em_negative_test (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (bg : V.sub B γ)
    (ord : ∀ i, P i → V.Ordinal i ∧ V.mem γ i) :
    sharpEMNegativeTest G B P ↔ sharpEMCompatibility V B P := by
  constructor
  · rintro ⟨cl,st⟩
    exact ⟨fun i j pi pj ij _ _ _ _ _ _ _ _ _ _ f g =>
      (sharp_actual_em_negative_closed_iff G f g ij).mp (cl i j pi pj ij _ _ _ _ _ _ _ _ _ _ f g),
      fun j pj _ _ _ _ _ cut =>
        (sharp_actual_em_negative_step G cut og bg (P := fun i => P i ∧ V.mem i j)
          (fun i h => ord i h.1)).mp (st j pj _ _ _ _ _ cut)⟩
  · rintro ⟨ag,good⟩
    exact ⟨fun i j pi pj ij _ _ _ _ _ _ _ _ _ _ f g =>
      (sharp_actual_em_negative_closed_iff G f g ij).mpr (ag i j pi pj ij _ _ _ _ _ _ _ _ _ _ f g),
      fun j pj _ _ _ _ _ cut =>
        (sharp_actual_em_negative_step G cut og bg (P := fun i => P i ∧ V.mem i j)
          (fun i h => ord i h.1)).mpr (good j pj _ _ _ _ _ cut)⟩
end IU13B2.Dyadic.InternalTree.Loom
