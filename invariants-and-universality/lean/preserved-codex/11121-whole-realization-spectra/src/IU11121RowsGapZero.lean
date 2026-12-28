import IU11121RowsCutGap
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


theorem gap_zero (law : Law V i b μ p d ρ) (mg : V.mem g d)
    (digit : ∀ q, ∃ n, V.mem n d ∧ V.app ρ n = V.empty ∧ GapBit V i g n q) :
    V.app ρ g = V.empty := by
  obtain ⟨Q,f,rq,mf,onto⟩ := IU11122.ratio_codes V
  obtain ⟨r,hr⟩ := V.relate V.omega d (push f (push ρ (push V.empty (push i (V.env g)))))
    (fun s => ∃ q, V.atPair (s 2) (s 0) q ∧ V.atPair (s 3) (s 1) (s 4) ∧
      GapBit V (s 5) (s 6) (s 1) q) (by unfold GapBit;sets16410)
  have pr := law.2.2.1
  have mρ := (probability_charge pr).1
  obtain ⟨h,mh,ev⟩ := select hr (by
    intro n mn
    obtain ⟨a,ma,zero,good⟩ := digit (V.app f n)
    have k := (mρ.2 _ ma).2
    rw [zero] at k
    exact ⟨_,ma,_,(mf.2 _ mn).2,k,good⟩)
  have get (n) (mn : V.mem n V.omega) : V.app ρ (V.app h n) = V.empty ∧
      GapBit V i g (V.app h n) (V.app f n) := by
    obtain ⟨q,fq,zero,k⟩ := ev _ mn
    change V.atPair f n q at fq
    rw [map_at mf fq]
    exact ⟨map_at mρ zero,k⟩
  obtain ⟨a,ma,un,zero⟩ := IU11122.null_patch_union pr mh fun _ m => (get _ m).1
  have thin : ThinEvent V i (omitE V g a) := by
    intro x y z mx my mz xy xz
    obtain ⟨gy,ny⟩ := (onO _ _ _ _).mp xy
    obtain ⟨gz,nz⟩ := (onO _ _ _ _).mp xz
    apply V.laws.ext
    intro q
    by_cases mq : V.mem q Q
    · obtain ⟨n,mn,rfl⟩ := onto q mq
      exact (get n mn).2 _ _ _ mx my mz gy gz
        (fun k => ny ((un _).mpr ⟨_,mn,k⟩)) (fun k => nz ((un _).mpr ⟨_,mn,k⟩))
    exact iff_of_false (fun k => mq ((rq _).mpr (((interval_cut law.1.1.1 my).2.1 _ k).1)))
      (fun k => mq ((rq _).mpr (((interval_cut law.1.1.1 mz).2.1 _ k).1)))
  have mt := inO (sigma_field pr.1) mg ma
  have zt := slices_to_null law mt
    ⟨_,sigma_empty law.1.2.1.1,law.1.2.1.2.2.2.1,
      fun _ mx _ => thin_null law.1.2.1 (law_atomless law) thin mx⟩
  apply sub_eq (V:=V)
  · rw [← zt]
    exact IU11122.measure_le_off_patch pr mg mt ma zero
      fun _ _ n m => (onO _ _ _ _).mpr ⟨m,n⟩
  exact fun _ m => (V.laws.empty_spec _ m).elim

theorem strip_total (pr : Probability V.toSets p d ρ) (pn : Probability V.toSets p d ν)
    (ed : V.sub e d) (base : SameBase V e ρ ν) (ma : V.mem a d) (mt : V.mem t d)
    (mz : V.mem z d) (le : StripLE V e ρ a ν z)
    (ge : StripLE V e ρ t ν (omitE V p z)) (zero : V.app ρ (omitE V p (joinE V a t)) = V.empty)
    (u) (mu : V.mem u e) : qty V ρ (meetE V u a) = qty V ν (meetE V u z) := by
  have al := sigma_field pr.1
  have cr := probability_charge pr
  have cn := probability_charge pn
  have m := ed _ mu
  apply le_antisymm (le _ mu)
  apply le_of_add_le_add_right (a := qty V ν (meetE V u (omitE V p z)))
  rw [strip_complement al cn m mz,← base _ mu,← strip_complement al cr m ma]
  refine add_le_add le_rfl (le_trans ?_ (ge _ mu))
  apply strip_dom pr m (inO al al.2.1 ma) mt (inO al al.2.1 (inJ al ma mt)) zero
  intro x _
  rw [onO,onO,onJ]
  tauto

theorem lower_representation (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (mz : V.mem z d) :
    ∃ a, V.mem a d ∧ LowerSide V i a ∧
      ∀ u, V.mem u e → qty V ρ (meetE V u a) = qty V ν (meetE V u z) := by
  obtain ⟨a,t,ma,mt,sa,_,le,ge,ua,ut⟩ := max_sides law pr be se ed mz
  have base := common_base law pr mar be ed
  have al := sigma_field pr.1
  have zero := gap_zero law (inO al al.2.1 (inJ al ma mt))
    (gap_digit law pr be se ed base mz ma mt ua ut)
  exact ⟨_,ma,sa,strip_total law.2.2.1 pr ed base ma mt mz le ge zero⟩

end
end IU11121.Spectra.FreshRows
