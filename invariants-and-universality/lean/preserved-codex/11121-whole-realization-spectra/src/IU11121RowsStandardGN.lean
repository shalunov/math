import IU11121RowsPurification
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


theorem standard_gn (bi : BorelI V.toSets i b) (plane : Product V.toSets i b i b p d)
    (gn : PartialGN V i b μ i b p d) (std : Standard V.toSets i b y c)
    (prod : Product V.toSets i b y c w e) : PartialGN V i b μ y c w e := by
  intro A sub partialA traces ν pr first
  have sig := bi.2.1
  obtain ⟨u,v,mu,mv,back⟩ := standard_retract bi std
  obtain ⟨h,mh,rh⟩ := vertical_map prod plane mu
  obtain ⟨η,pη,marg,ev⟩ := joint_push pr first sig std.2.1 sig prod plane mh
    (fun x z mx mz => ⟨_,(mu.1.2 _ mz).1,rh _ _ mx mz⟩)
  obtain ⟨B,hB⟩ := V.cut p (push A (V.env u)) (fun s =>
    ∃ x z t, s 0 = V.ordered x t ∧ V.atPair (s 1) x z ∧ V.atPair (s 2) z t)
    (by sets16410)
  have bp : V.sub B p := fun _ m => ((hB _).mp m).1
  have read (x t) (m : V.atPair B x t) :
      ∃ z, V.mem z y ∧ V.atPair A x z ∧ V.app u z = t := by
    obtain ⟨_,q,z,r,eq,az,ut⟩ := (hB _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨z,((prod_mem prod.1).mp (sub _ az)).2,az,map_at mu.1 ut⟩
  have funB : ∀ x t r, V.atPair B x t → V.atPair B x r → t = r := by
    intro x t r xt xr
    obtain ⟨z,_,az,rfl⟩ := read _ _ xt
    obtain ⟨z',_,az',rfl⟩ := read _ _ xr
    rw [partialA _ _ _ az az']
  have null : NullTraces V i b μ i b B := by
    intro g mg
    obtain ⟨k,mk,eq⟩ := measurable_follow mg mv
    obtain ⟨r,mr,zr,off⟩ := traces _ mk
    refine ⟨_,mr,zr,?_⟩
    intro x mx no hit
    obtain ⟨z,mz,az,uz⟩ := read _ _ hit
    apply off _ mx no
    rw [eq _ mx,← uz,back _ mz]
    exact az
  obtain ⟨t,mt,zero,encl⟩ := gn _ bp funB null η pη marg
  obtain ⟨a,ma,pre⟩ := mh.2 _ mt
  refine ⟨a,ma,(ev _ _ mt ma pre).symm.trans zero,?_⟩
  intro z mz
  have mw := sub _ mz
  obtain ⟨x,q,mx,mq,rfl⟩ := (prod.1 _).mp mw
  rw [pre,rh _ _ mx mq]
  exact ⟨mw,encl _ ((hB _).mpr ⟨(prod_mem plane.1).mpr
    ⟨mx,(mu.1.2 _ mq).1⟩,_,_,_,rfl,mz,(mu.1.2 _ mq).2⟩)⟩

theorem first_from_agreement_and_null (law : Law V i b μ p d ρ)
    (agree : IU11122.RealAgreement V) (gn : PartialGN V i b μ i b p d) :
    First V.toSets i b μ := by
  have dense : ForGraphs V.toSets i b μ (DenseExtreme V.toSets) :=
    fun _ _ _ _ _ std prod mf => dense_from_null law std.2.1 prod
      (standard_gn law.1.1 law.2.1 gn std prod) mf
  exact ⟨law.1,extensions_from_extremes law.1
    (extremes_from_agreement law.1 (law_atomless law) agree),
    pure_spectrum_of_density law (fun F => dense _ _ _ _ F (interval_standard law.1) law.2.1),
    dense⟩

end
end IU11121.Spectra.FreshRows
