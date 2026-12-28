import IU13BNativeMSCandidateTowerIdentity
import IU13BNativeMSCandidateBankRows
import IU13BNativeMSFixedFullArrays

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_raw_candidate_bank_rows_with_projection
    {κ U V J H F d π i q T A B G I FY FN VY VN QMap : M.obj}
    (mk : Measurable M κ) (hU : Ultra M κ U) (nu : NormalMeasure M κ U)
    (jm : M.Map J M.omega V)
    (start : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) κ) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (power : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n))
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (pair : Pairing M q)
    (yf : ∀ x, M.mem x I → M.Map (M.app FY x) M.omega VY)
    (nf : ∀ x, M.mem x I → M.Map (M.app FN x) M.omega VN)
    (bankRead : ∀ n a Q R C D, M.mem n M.omega →
      PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q →
      M.Rel Q Q R (KBLtWord M) → NumberCut M Q d n C → OrderCut M R C D →
      ∃ u, M.sub u (M.app H n) ∧ same M (M.app H n) a u ∧
        C = M.app A (M.ordered n u) ∧ D = M.app B (M.ordered n u) ∧
        PackStage M κ M.omega J (M.app A (M.ordered n u)) (M.app B (M.ordered n u))
          (M.app G (M.ordered n u)))
    (labels : ∀ z a j, M.mem (M.ordered z a) I → M.mem j M.omega →
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        StageFieldRead M .labels (M.app G (M.ordered j u)) (M.app (M.app FY (M.ordered z a)) j))
    (meas : ∀ z a j, M.mem (M.ordered z a) I → M.mem j M.omega →
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        StageFieldRead M .measure (M.app G (M.ordered j u)) (M.app (M.app FN (M.ordered z a)) j))
    (raw : ∀ z a, M.mem (M.ordered z a) I → PassingWords M F π i q T
      M.omega M.empty a M.empty M.empty (M.app QMap (M.ordered z a))) :
    ∀ z a, M.mem (M.ordered z a) I →
      ∃ VS VO VX VP S O R L X P,
        M.Rel (M.app QMap (M.ordered z a)) (M.app QMap (M.ordered z a)) R (KBLtWord M) ∧
        M.Map S M.omega VS ∧ M.Map O M.omega VO ∧ M.Map L M.omega M.omega ∧
        M.Map X M.omega VX ∧ M.Map P M.omega VP ∧
        (∀ j, M.mem j M.omega → NumberCut M (M.app QMap (M.ordered z a)) d j (M.app S j) ∧
          OrderCut M R (M.app S j) (M.app O j)) ∧
        (∀ j, M.mem j M.omega → SortedLabelStage M κ J (M.app L j) (M.app S j) (M.app O j)
          (M.app X j) (M.app (M.app FY (M.ordered z a)) j) (M.app P j) (M.app (M.app FN (M.ordered z a)) j)) ∧
        (∀ i j, M.mem i M.omega → M.mem j M.omega → M.sub i j →
          ∃ p, M.Map p (M.app (M.app FY (M.ordered z a)) j) (M.app (M.app FY (M.ordered z a)) i) ∧
            (∀ v, M.mem v (M.app (M.app FY (M.ordered z a)) j) → M.sub (M.app p v) v) ∧
            MeasuresBy M (M.app (M.app FY (M.ordered z a)) j) (M.app (M.app FY (M.ordered z a)) i)
              (M.app (M.app FN (M.ordered z a)) j) (M.app (M.app FN (M.ordered z a)) i) p) ∧
        (CountableLabelComplete M κ (M.app QMap (M.ordered z a))
          (M.app FY (M.ordered z a)) (M.app FN (M.ordered z a)) ↔
          ¬RawConstrainedSupport M π i T M.omega M.empty a M.empty M.empty) := by
  intro z a za
  have em : M.Map M.empty M.empty M.omega :=
    ⟨fun a h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
  obtain ⟨VS,VO,VX,_,VP,_,S,O,R,L,X,Y,P,N,r,cuts,sm,om,lm,xm,ym',pm,nm',stages,proj,law⟩ :=
    raw_nor_full_label_arrays_on_fixed_measure mk hU nu jm start step power word dm di
      pair em M.laws.infinity.1.1 (fun _ h => h) grid (raw _ _ za)
  have eq j (jw : M.mem j M.omega) :
      M.app Y j = M.app (M.app FY (M.ordered z a)) j ∧
      M.app N j = M.app (M.app FN (M.ordered z a)) j := by
    obtain ⟨u,us,ua,eqA,eqB,pack⟩ := bankRead _ _ _ _ _ _ jw (raw _ _ za) r
      (cuts _ jw).1 (cuts _ jw).2
    obtain ⟨u₁,h₁,field₁⟩ := labels _ _ _ za jw
    obtain ⟨u₂,h₂,field₂⟩ := meas _ _ _ za jw
    rw [finite_candidate_prefix_unique h₁ us ua] at field₁
    rw [finite_candidate_prefix_unique h₂ us ua] at field₂
    have lw := (lm.2 _ jw).1
    obtain ⟨scope,_,_,XX,xx,fil,_⟩ := power _ lw
    have ex : XX = M.app X j := M.laws.ext _ _ (fun t =>
      (xx t).trans (((stages _ jw).1.words t).symm))
    have own := normal_stage_packet_from_data jm lw (stages _ jw).1 (ex ▸ fil) scope (stages _ jw).2
    rw [eqA,eqB] at own
    have eq := canonical_pack_stage_unique jm
      (fun n nw => by
        obtain ⟨f,_,_,X,x,h,_⟩ := power _ nw
        exact ⟨f,X,fun t => (x t).trans supportMap_iff.symm,h⟩) own pack
    rw [←eq] at field₁ field₂
    exact ⟨stage_field_unique ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ field₁,
      stage_field_unique ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ field₂⟩
  have graphs {f g A B : M.obj} (fm : M.Map f M.omega A) (gm : M.Map g M.omega B)
      (e : ∀ j, M.mem j M.omega → M.app f j = M.app g j) : f = g := by
    apply M.laws.ext
    intro p
    constructor
    · intro pf
      obtain ⟨j,jw,rfl⟩ := fm.1 _ pf
      exact (e _ jw).symm ▸ (gm.2 _ jw).2
    · intro pg
      obtain ⟨j,jw,rfl⟩ := gm.1 _ pg
      exact (e _ jw) ▸ (fm.2 _ jw).2
  have eY := graphs ym' (yf _ za) (fun j jw => (eq _ jw).1)
  have eN := graphs nm' (nf _ za) (fun j jw => (eq _ jw).2)
  refine ⟨VS,VO,VX,VP,S,O,R,L,X,P,r,sm,om,lm,xm,pm,cuts,?_,?_,eY ▸ eN ▸ law⟩
  · exact eY ▸ eN ▸ (fun j jw => (stages _ jw).1)
  · rw [←eY,←eN]
    exact proj

end IU13B1.NativeProjection
