import IU13BNativeMSSingleOriginalStream
import IU13BNativeMSCandidateTowerRows
import IU13BNativeMSGameFailureBank

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_original_accepted_real_has_complete_tower
    {κ U V J H F d π i q T A B Pack Keys Y N C CY CN CC a q₀ S A₀ I z B₀ D L K x : M.obj}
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
    (grid : Grid M π) (iw : M.mem i M.omega) (pair : Pairing M q)
    (book : Codebook M A₀ I z B₀ D) (root : M.mem x A₀)
    (numeric : ∀ a b, real M a → M.Map b M.omega M.omega →
      (NumericFrozenTest M q₀ S false a b ↔ FrozenTest M A₀ I z B₀ D L K x false a b))
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A₀ L K I z B₀ D n u s ∧ SignedPrefix M I z x s false))
    (ar : real M a) (accepted : ¬NumericRejects M π i q₀ S a)
    (keys : M.Product M.omega (M.power M.omega) Keys) (hm : M.Map H M.omega M.omega)
    (ym : M.Map Y Keys CY) (nm : M.Map N Keys CN) (cm : M.Map C Keys CC)
    (read : ∀ s, M.mem s Keys →
      StageFieldRead M .labels (M.app Pack s) (M.app Y s) ∧
      StageFieldRead M .measure (M.app Pack s) (M.app N s))
    (bankRead : ∀ n a Q R C D, M.mem n M.omega →
      PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q →
      M.Rel Q Q R (KBLtWord M) → NumberCut M Q d n C → OrderCut M R C D →
      ∃ u, M.sub u (M.app H n) ∧ same M (M.app H n) a u ∧
        C = M.app A (M.ordered n u) ∧ D = M.app B (M.ordered n u) ∧
        PackStage M κ M.omega J (M.app A (M.ordered n u)) (M.app B (M.ordered n u))
          (M.app Pack (M.ordered n u))) :
    ∃ f y n c Q VS VO VX VP SM OM LR X LRMap, M.Map f M.omega Keys ∧ M.Map y M.omega CY ∧ M.Map n M.omega CN ∧
      M.Map c M.omega CC ∧
      (∀ j, M.mem j M.omega → ∃ u, ExactBitPrefix M (M.app H j) a u ∧
        M.app f j = M.ordered j u ∧ M.app y j = M.app Y (M.ordered j u) ∧
        M.app n j = M.app N (M.ordered j u) ∧ M.app c j = M.app C (M.ordered j u)) ∧
      (∀ b j, M.mem b M.omega → M.mem j M.omega → M.sub b j →
        ∃ p, M.Map p (M.app y j) (M.app y b) ∧
          (∀ v, M.mem v (M.app y j) → M.sub (M.app p v) v) ∧
          MeasuresBy M (M.app y j) (M.app y b) (M.app n j) (M.app n b) p) ∧
      PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q ∧
      M.Map SM M.omega VS ∧ M.Map OM M.omega VO ∧ M.Map LR M.omega M.omega ∧
      M.Map X M.omega VX ∧ M.Map LRMap M.omega VP ∧
      (∀ j, M.mem j M.omega → SortedLabelStage M κ J (M.app LR j) (M.app SM j) (M.app OM j)
        (M.app X j) (M.app y j) (M.app LRMap j) (M.app n j)) ∧
      CountableLabelComplete M κ Q y n := by
  obtain ⟨f,y,n,c,fm,ym',nm',cm',visible⟩ :=
    actual_single_real_original_prefix_stream (a := a) keys hm ym nm cm
  obtain ⟨Q,raw⟩ := exists_passingWords M F π i q T M.omega M.empty a M.empty M.empty
  have em : M.Map M.empty M.empty M.omega :=
    ⟨fun a h => (M.laws.empty_spec _ h).elim,fun a h => (M.laws.empty_spec _ h).elim⟩
  obtain ⟨VS,VO,VX,_,VP,_,SM,OM,R,L,X,Y',P,N',r,cuts,sm,om,lm,xm,yy,pm,nn,stages,proj,law⟩ :=
    raw_nor_full_label_arrays_on_fixed_measure mk hU nu jm start step power word dm di
      pair em M.laws.infinity.1.1 (fun _ h => h) grid raw
  have row j (jw : M.mem j M.omega) :
      M.app Y' j = M.app y j ∧ M.app N' j = M.app n j := by
    obtain ⟨u,p,e,yu,nu,_⟩ := visible _ jw
    obtain ⟨v,vs,vagree,as',bs',pk⟩ :=
      bankRead _ _ _ _ _ _ jw raw r (cuts _ jw).1 (cuts _ jw).2
    have uv := finite_candidate_prefix_unique p vs vagree
    subst v
    have keyMem : M.mem (M.ordered j u) Keys := e ▸ (fm.2 _ jw).1
    have kω := (lm.2 _ jw).1
    obtain ⟨sc,_,_,X₀,sX₀,fil,_⟩ := power _ kω
    have eX : X₀ = M.app X j :=
      M.laws.ext _ _ (fun t => (sX₀ t).trans ((stages _ jw).1.words t).symm)
    have own := normal_stage_packet_from_data jm kω (stages _ jw).1 (eX ▸ fil) sc (stages _ jw).2
    rw [as',bs'] at own
    have eq' := canonical_pack_stage_unique jm
      (fun n nw => by
        obtain ⟨f,_,_,X,x,h,_⟩ := power _ nw
        exact ⟨f,X,fun t => (x t).trans supportMap_iff.symm,h⟩) own pk
    have yRead := (read _ keyMem).1
    have nRead := (read _ keyMem).2
    rw [←eq'] at yRead nRead
    exact ⟨(stage_field_unique ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ yRead).trans yu.symm,
      (stage_field_unique ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ nRead).trans nu.symm⟩

  have maps {x y CX CY : M.obj} (xm : M.Map x M.omega CX) (ym : M.Map y M.omega CY)
      (same : ∀ j, M.mem j M.omega → M.app x j = M.app y j) : x = y := by
    apply M.laws.ext
    intro p
    constructor
    · intro h
      obtain ⟨j,jw,rfl⟩ := xm.1 _ h
      exact (same _ jw).symm ▸ (ym.2 _ jw).2
    · intro h
      obtain ⟨j,jw,rfl⟩ := ym.1 _ h
      exact (same _ jw) ▸ (xm.2 _ jw).2
  have ySame := maps yy ym' (fun j jw => (row _ jw).1)
  have nSame := maps nn nm' (fun j jw => (row _ jw).2)
  refine ⟨f,y,n,c,Q,VS,VO,VX,VP,SM,OM,L,X,P,fm,ym',nm',cm',visible,?_,raw,sm,om,lm,xm,pm,?_,?_⟩
  · rw [←ySame,←nSame]
    exact proj
  · rw [←ySame,←nSame]
    exact fun j jw => (stages _ jw).1
  · rw [←ySame,←nSame]
    apply law.mpr
    intro branch
    exact accepted ((original_numeric_rejects_iff_actual_word_branch grid iw pair word book root ar
      numeric table raw).mpr ((passingWords_branch_for_full_input word pair em M.laws.infinity.1.1
        (fun _ h => h) grid raw).mpr branch))

end IU13B1.NativeProjection
