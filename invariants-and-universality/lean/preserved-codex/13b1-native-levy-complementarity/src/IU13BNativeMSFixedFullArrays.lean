import IU13BNativeMSFullRawRank
import IU13BNativeMSStageMassArrays

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.NativeProjection IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
variable {M : ZFCModel.{0}}

theorem raw_nor_full_label_arrays_on_fixed_measure {κ U VJ J F d π i q T m n u v b₀ Q : M.obj}
    (mk : Measurable M κ) (hU : Ultra M κ U) (nu : NormalMeasure M κ U)
    (jm : M.Map J M.omega VJ)
    (start : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) κ) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (power : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n))
    (words : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (pair : Pairing M q) (b₀m : M.Map b₀ n M.omega) (nw : M.mem n M.omega)
    (mw : M.sub m M.omega) (grid : Grid M π) (h : PassingWords M F π i q T m n u v b₀ Q) :
    ∃ VS VO VX VY VP VN S O R L X Y P N,
      M.Rel Q Q R (KBLtWord M) ∧
      (∀ j, M.mem j M.omega → NumberCut M Q d j (M.app S j) ∧
        OrderCut M R (M.app S j) (M.app O j)) ∧
      M.Map S M.omega VS ∧ M.Map O M.omega VO ∧ M.Map L M.omega M.omega ∧
      M.Map X M.omega VX ∧ M.Map Y M.omega VY ∧ M.Map P M.omega VP ∧ M.Map N M.omega VN ∧
      (∀ j, M.mem j M.omega → SortedLabelStage M κ J (M.app L j)
        (M.app S j) (M.app O j) (M.app X j) (M.app Y j) (M.app P j) (M.app N j) ∧
        (∀ D, M.mem D (M.app N j) ↔ M.sub D (M.app Y j) ∧
          LargePull M (M.app X j) (M.app J (M.app L j)) (M.app P j) D)) ∧
      (∀ i j, M.mem i M.omega → M.mem j M.omega → M.sub i j →
        ∃ s, M.Map s (M.app Y j) (M.app Y i) ∧
          (∀ a, M.mem a (M.app Y j) → M.sub (M.app s a) a) ∧
          MeasuresBy M (M.app Y j) (M.app Y i) (M.app N j) (M.app N i) s) ∧
      (CountableLabelComplete M κ Q Y N ↔ ¬RawConstrainedSupport M π i T m n u v b₀) := by
  obtain ⟨d',rD⟩ := M.relate Q M.omega (M.env d) (fun s => M.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change M.Rel Q M.omega d' (M.atPair d) at rD
  obtain ⟨dQ,readD⟩ := rD.map (by
    intro a aq
    have v := dm.2 _ ((h _).mp aq).1
    exact ⟨_,v.1,v.2,fun _ _ e => (map_at dm e).symm⟩)
  have dI : M.InjOn d' Q := fun a b aq bq e => di _ _ ((h _).mp aq).1 ((h _).mp bq).1
    ((map_at dm (readD _ aq)).trans (e.trans (map_at dm (readD _ bq)).symm))
  obtain ⟨R,r,tot,_,_⟩ := raw_nor_kb_order words h
  have ram := finite_measure_ramsey hU nu mk.1.1 mk.2.1 jm start step (fun i iw => (power _ iw).1)
  have coherent := finite_measure_coherent hU jm start step (fun i iw => ⟨(power _ iw).1,
    by obtain ⟨X,x,f,_⟩ := (power _ iw).2.2.2; exact ⟨X,x,f⟩⟩)
  obtain ⟨VS,VO,S,O,sm,om,cut,mono,cover⟩ := exact_number_cut_orders dQ dI
  obtain ⟨C,F,fm,pack⟩ := finite_stage_family sm om dQ dI r tot
    (fun j jw => ⟨(cut _ jw).1,(cut _ jw).2.1⟩)
    (fun j jw => ⟨(power _ jw).1,(power _ jw).2.2.1,
      by obtain ⟨X,x,f,_⟩ := (power _ jw).2.2.2; exact ⟨X,x,f⟩⟩) jm
  obtain ⟨VX,VY,VP,VN,L,X,Y,P,N,lm,xm,ym,pm,nm,stages⟩ :=
    sorted_stage_arrays_with_mass jm fm pack (fun j jw => ⟨(power _ jw).1,
      by obtain ⟨X,x,f,_⟩ := (power _ jw).2.2.2; exact ⟨X,x,f⟩⟩)
  have stage j (jw : M.mem j M.omega) := (stages _ jw).1
  have hpower j (jw : M.mem j M.omega) : PowerFilter M (M.app X j) (M.app J (M.app L j)) ∧
      PowerScope M (M.app L j) κ (M.app J (M.app L j)) ∧
      LargePred M (M.app J (M.app L j)) (IncreasingWord M (M.app L j)) := by
    obtain ⟨scope,_,inc,X',x',fil,_⟩ := power _ (lm.2 _ jw).1
    have eq : X' = M.app X j := M.laws.ext _ _ (fun t => (x' t).trans ((stage _ jw).words t).symm)
    exact ⟨eq ▸ fil,scope,inc⟩
  have hsub j (jw : M.mem j M.omega) : StageSubset M Q R (M.app S j) (M.app O j) := by
    refine ⟨fun a sa => (((cut _ jw).1 a).mp sa).1,fun a b _ _ e => ?_⟩
    obtain ⟨x,y,_,_,e',xy⟩ := ((cut _ jw).2.1 _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e'
    exact xy
  have hdom j a b (jw : M.mem j M.omega) (e : M.atPair (M.app O j) a b) :
      M.mem a (M.app S j) ∧ M.mem b (M.app S j) := by
    obtain ⟨x,y,xa,ya,e',_⟩ := ((cut _ jw).2.1 _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e'
    exact ⟨xa,ya⟩
  refine ⟨VS,VO,VX,VY,VP,VN,S,O,R,L,X,Y,P,N,r,fun j jw => ⟨?_,(cut _ jw).2.1⟩,sm,om,lm,xm,ym,pm,nm,stages,?_,?_⟩
  · intro a
    rw [(cut _ jw).1 a]
    exact and_congr_right (fun aQ => exists_congr (fun j => and_congr_right
      (fun ji => (rD.2 _ _ aQ (M.omega_ord.1 _ jw _ ji)))))
  · intro i j iw jw inc
    obtain ⟨sub',edge⟩ := mono _ _ iw jw inc
    obtain ⟨f,fm,fi,fo,ord,pr⟩ := (stage _ iw).sort
    obtain ⟨f',f'm,_,_,ord',pr'⟩ := (stage _ jw).sort
    exact finite_label_restriction (lm.2 _ iw).1 (lm.2 _ jw).1 jm
      (coherent _ (lm.2 _ jw).1) sub' fm fi fo f'm ord ord' (fun a b _ _ e => edge _ _ e)
      (stage _ iw).words (stage _ jw).words (stage _ iw).labels (stage _ jw).labels
      (stage _ iw).labelMap (stage _ jw).labelMap pr pr' (stage _ iw).mass (stage _ jw).mass
  · have iffRank := raw_nor_full_support_iff_no_kb_ordinal_rank mk words dm di pair b₀m nw mw grid h r tot
    constructor
    · intro complete
      exact iffRank.mpr (rank_of_label_tower_complete om ym stage hpower hdom cover complete)
    · intro no V D dm' dD
      obtain ⟨g,gm,rank⟩ := iffRank.mp no
      exact countable_label_tower_of_rank hU mk.1.1 mk.2.1 lm xm pm dm' gm rank ram stage hsub dD

end IU13B1.Large
