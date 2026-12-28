import IU13BNativeMSActualOriginalWeakComplement
import IU13BNativeMSLiftLevyRetained
import IU13BNativeMSLevyRetainedOrdinal
import IU13BNativeMSCommonFactorHeight
import IU13BNativeMSFrozenNoGap
import IU13BNativeExactNumericGap
import IU13BNativeActualNumericNoOverlap

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_original_two_typed_numeric_games_have_no_levy_gap
    {δ κ B : M.obj}
    (wd : Woodin M δ) (below : M.mem M.omegaTwo δ) (dk : M.mem δ κ)
    (mk : Measurable M κ)
    (pos : Two M (M.atPair B)) (neg : Two M (fun l r => ¬ M.atPair B l r)) :
    ∃ π U W, Grid M π ∧
      (∃ F d, OrdinalGameTree M F d κ U) ∧
      (∃ F d, OrdinalGameTree M F d κ W) ∧
      (∀ l r, real M l → real M r → (GameTreeProjects M π κ U l r ↔ M.atPair B l r) ∧
        (GameTreeProjects M π κ W l r ↔ ¬M.atPair B l r)) ∧
      (∀ G (g : Generic (levyOrder M δ) G),
        let A := levyPresentation M δ
        let E := extension A g
        let e := checkInclusion A g
        ¬MissingBranch E (e.j π) (e.j κ) (e.j U) (e.j W) ∧
        ¬BothBranches E (e.j π) (e.j κ) (e.j U) (e.j W)) := by
  obtain ⟨π,grid⟩ := Cross.grid_exists M
  have cap := retained_ordinal_alphabet below dk mk
  classical
  obtain ⟨p⟩ := actual_original_ground_and_receiving_program_source grid pos cap
  obtain ⟨n⟩ := actual_original_ground_and_receiving_program_source grid neg cap
  have groundGap : ¬NumericGap M π (M.succ M.two) p.q p.program n.q n.program := by
    rintro ⟨l,r,lr,rr,lp,ln⟩
    exact ln ((n.original _ _ lr rr).1.mp (fun hit => lp ((p.original _ _ lr rr).1.mp hit)))
  obtain ⟨θ,θord,rankSmall,rankLevy⟩ := native_levy_retained_rank_ordinal wd.1 dk mk
  have θ0 : M.mem M.empty θ := by
    have κOrd := mk.1.1
    rcases ord_compare θord κOrd with h | h
    · exact h _ (κOrd.1 _ mk.2.1 _ M.laws.infinity.1.1)
    · exact (rankSmall (sub_bound (κOrd.1 _ h))).elim
  refine ⟨π,p.positiveTree,n.positiveTree,grid,p.typed,n.typed,?_,?_⟩
  · intro l r lr rr
    exact ⟨((p.original _ _ lr rr).2).symm,((n.original _ _ lr rr).2).symm⟩
  · intro G g
    let A := levyPresentation M δ
    let E := extension A g
    let e := checkInclusion A g
    obtain ⟨U,B,F,V,J,U',V',J',u,norm,u',norm',fm,jm,jm',j0,j0',old,new,pow,pow'⟩ :=
      native_original_levy_finite_measure_sequence_retained wd.1 dk mk g
    obtain ⟨θord',unif'⟩ := rankLevy g
    have θ0' : E.mem E.empty (e.j θ) := e.zero ▸ (e.mem _ _).mpr θ0
    have mk' := (levy_retains_alphabet wd.1 dk mk g).1
    have cap' := (levy_retains_alphabet wd.1 dk mk g).2
    have small : Small M κ A.carrier := ⟨δ,dk,levy_carrier_bound wd.1⟩
    have step k (kw : M.mem k M.omega) :
        ∃ X, (∀ t, M.mem t X ↔ M.Map t (M.succ k) κ) ∧
          FiniteSuccSpec M k U (M.app J k) X (M.app J (M.succ k)) :=
      ⟨_,fun t => ((old _ (M.laws.infinity.1.2 _ kw)).1 t).trans supportMap_iff,(old _ kw).2⟩
    have step' k (kw : E.mem k E.omega) :
        ∃ X, (∀ t, E.mem t X ↔ E.Map t (E.succ k) (e.j κ)) ∧
          FiniteSuccSpec E k U' (E.app J' k) X (E.app J' (E.succ k)) :=
      ⟨_,fun t => ((new _ (E.laws.infinity.1.2 _ kw)).1 t).trans supportMap_iff,(new _ kw).2.1⟩
    have coh := finite_measure_coherent u jm j0 step (fun k kw => by
      obtain ⟨sc,_,_,X,st,fi,_⟩ := pow k kw
      exact ⟨sc,X,st,fi⟩)
    have comp k X (kw : M.mem k M.omega) (st : SupportStock M k κ X) :
        NativeSupportLift e X (M.app J k) (E.app J' (e.j k)) := by
      have eq : X = M.app F k := M.laws.ext _ _ (fun t => (st t).trans (((old _ kw).1 t).symm))
      subst X
      have kw' : E.mem (e.j k) E.omega := e.natural ▸ (e.mem _ _).mpr kw
      have native := (new _ kw').2.2 _ _ _
        ((e.graph _ _ _).mpr (fm.2 _ kw).2) ((e.graph _ _ _).mpr (jm.2 _ kw).2) (jm'.2 _ kw').2
      intro D
      exact (native D).trans (and_congr_right fun _ =>
        ⟨fun ⟨x,xm,sub⟩ => by
          obtain ⟨xOld,xmOld,rfl⟩ := (e.members _ _).mp xm
          exact ⟨xOld,xmOld,sub⟩,
          fun ⟨x,xm,sub⟩ => ⟨e.j x,(e.mem _ _).mpr xm,sub⟩⟩)
    obtain ⟨pP⟩ := actual_prepare_original_weak_packet mk.1.1 mk.2.1 θord
      p.words p.numbering p.distinct p.windows p.localOld jm pow coh
    obtain ⟨nP⟩ := actual_prepare_original_weak_packet mk.1.1 mk.2.1 θord
      n.words n.numbering n.distinct n.windows n.localOld jm pow coh
    obtain ⟨Ω,Ωord,Ω0,pBound,nBound⟩ :=
      native_common_packed_ordinal_height pP.OPMap nP.OPMap pP.typed nP.typed
    obtain ⟨IF,Ht,EF,PT,pc,pr,pf⟩ :=
      actual_prepared_original_sign_has_weak_complement A g p pP pBound grid mk u norm
        mk.1.1 mk.2.1 θord Ω0 small jm j0 step pow mk' u' norm' mk'.1.1 ⟨mk'.1,.inr mk'.2.1⟩ mk'.2.1
        θord' θ0' unif' jm' j0' step' pow' comp
    obtain ⟨JG,Kt,JGf,NT,nc,nr,nf⟩ :=
      actual_prepared_original_sign_has_weak_complement A g n nP nBound grid mk u norm
        mk.1.1 mk.2.1 θord Ω0 small jm j0 step pow mk' u' norm' mk'.1.1 ⟨mk'.1,.inr mk'.2.1⟩ mk'.2.1
        θord' θ0' unif' jm' j0' step' pow' comp
    have nog := frozen_weak_complement_has_no_new_numeric_gap e pc nc groundGap
      (fun l r _ _ h => pr l r h) (fun l r _ _ h => nr l r h)
      (fun l r _ _ h => pf l r h) (fun l r _ _ h => nf l r h)
    refine ⟨?_,?_⟩
    · rintro ⟨l,r,lr,rr,lp,ln⟩
      exact nog ⟨l,r,lr,rr,fun h => lp ((p.stable E e cap' _ _).mp h),
        fun h => ln ((n.stable E e cap' _ _).mp h)⟩
    · rintro ⟨l,r,lr,rr,lu,rw⟩
      obtain ⟨Fp,dp,tp⟩ := p.typed
      obtain ⟨Fn,dn,tn⟩ := n.typed
      exact ordinal_game_nonoverlap_check grid tp tn
        (fun l r lr rr h => ((n.original _ _ lr rr).2.mpr h.2)
          ((p.original _ _ lr rr).2.mpr h.1)) e _ _ ⟨lu,rw⟩

end IU13B1.NativeProjection
