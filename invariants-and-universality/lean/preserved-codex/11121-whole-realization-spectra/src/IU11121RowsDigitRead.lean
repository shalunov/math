import IU11121RowsLegalBits
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization IU11122

theorem unit_enumerated (lb : Leb V.toSets i b μ) : Enumerated V (V.app μ i) := by
  obtain ⟨y,my⟩ := inhabited_of_ne (V:=V) (interval_standard lb).1
  obtain ⟨_,ne,sub,_⟩ := (interval_full lb.1 lb.2.1 _).mp my
  obtain ⟨q,mq⟩ := inhabited_of_ne (V:=V) ne
  exact onto_of_small (unit_countable lb.2.1.2.2.2.2.1) ⟨_,sub q mq⟩

theorem decode_roster (lb : Leb V.toSets i b μ) (sig : Sigma V.toSets p d)
    (mf : V.Map f (V.app μ i) d) :
    ∃ T C, Meas V.toSets p d i b T ∧ V.mem C d ∧
      (∀ z, V.mem z p → (V.mem z C ↔ GoodDigits V (V.app μ i) f z)) ∧
      (∀ z, V.mem z C → LegalValue V (V.app μ i) f z (V.app T z)) ∧
      ∀ z y, V.mem z p → V.mem y i → LegalValue V (V.app μ i) f z y → V.app T z = y := by
  obtain ⟨u,mu⟩ := inhabited_of_ne (V:=V) (interval_standard lb).1
  obtain ⟨C,mC,good⟩ := digits_observed sig (unit_enumerated lb) mf
  obtain ⟨r,hr⟩ := V.relate p i (push C (push (V.app μ i) (push f (V.env u))))
    (fun s => (V.mem (s 0) (s 2) ∧ LegalValue V (s 3) (s 4) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 5)) (by unfold LegalValue;sets16410)
  obtain ⟨T,mT,read⟩ := select hr (by
    intro z mz
    by_cases h : V.mem z C
    · obtain ⟨y,my,hy⟩ := (digits_iff lb mf).mp ((good _ mz).mp h)
      exact ⟨y,my,.inl ⟨h,hy⟩⟩
    exact ⟨u,mu,.inr ⟨h,rfl⟩⟩)
  have val (z) (m : V.mem z C) : LegalValue V (V.app μ i) f z (V.app T z) :=
    ((read _ (event_subset sig mC _ m)).resolve_right (fun k => k.1 m)).2
  refine ⟨T,C,ray_meas sig (interval_rays lb.1) mT ?_,mC,good,val,?_⟩
  · intro q
    have mc : Observed V p d (fun z => V.mem z C) := ⟨_,mC,fun _ _ => Iff.rfl⟩
    have bit : Observed V p d (fun z => V.mem q (V.app μ i) ∧ ¬ V.mem z (V.app f q)) := by
      by_cases h : V.mem q (V.app μ i)
      · exact obs_and sig (obs_const sig _) (obs_not sig ⟨_,(mf.2 _ h).1,fun _ _ => Iff.rfl⟩)
      exact obs_congr (obs_const sig False) fun _ _ => iff_of_false id (fun k => h k.1)
    apply obs_congr (obs_or sig (obs_and sig mc bit)
      (obs_and sig (obs_not sig mc) (obs_const sig (V.mem q u))))
    intro z mz
    by_cases h : V.mem z C
    · simp only [h,true_and,not_true_eq_false,false_and,or_false]
      exact ((legal_read mf).mp (val _ h) q).symm
    have eq : V.app T z = u := ((read _ mz).resolve_left fun k => h k.1).2
    simp only [h,false_and,false_or,not_false_eq_true,true_and,eq]
  intro z y mz my hy
  have h := val z ((good _ mz).mpr ((digits_iff lb mf).mpr ⟨_,my,hy⟩))
  exact V.laws.ext _ _ fun q => (h _).trans (hy q).symm

theorem roster_exception (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (base : SameBase V e ρ ν) (ro : RayRoster V i (V.app μ i) p d e ρ ν f g)
    (mC : V.mem C d) (good : ∀ z, V.mem z p → (V.mem z C ↔ GoodDigits V (V.app μ i) f z)) :
    V.app ρ (omitE V p C) = V.empty := by
  obtain ⟨a,ma,za,ends⟩ := both_bits law pr be se ed base ro
  obtain ⟨t,mt,zt,round⟩ := round_bits law pr be se ed base ro
  have al := sigma_field pr.1
  have mj := inJ al ma mt
  apply null_down law.2.2.1 mj (inO al al.2.1 mC) _
    (null_patch_step law.2.2.1 ma mt mj (onJ _ _ _) za zt)
  intro z h
  obtain ⟨m,n⟩ := (onO _ _ _ _).mp h
  by_contra no
  rw [onJ] at no
  exact n ((good _ m).mpr ⟨ends _ m (fun k => no (.inl k)),round _ m (fun k => no (.inr k))⟩)

end
end IU11121.Spectra.FreshRows
