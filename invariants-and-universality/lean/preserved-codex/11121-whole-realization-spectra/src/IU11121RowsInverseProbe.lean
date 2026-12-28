import IU11121RowsInverseQuery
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


theorem inverse_probe (lb : Leb V.toSets i b μ) (prod : Product V.toSets i b i b p d)
    (mf : V.Map f (V.app μ i) d) (base : RayBase V i H) :
    ∃ K, Meas V.toSets p d i b K ∧ ∀ z u, V.mem z p → V.mem u i →
      (∀ q, V.mem q u ↔ InverseBit V H (V.app μ i) f q z) → V.app K z = u := by
  obtain ⟨x,mx⟩ := inhabited_of_ne (V:=V) (interval_standard lb).1
  obtain ⟨r,mr,_⟩ := base_below lb.1.1 base mx
  have en : IU11122.Enumerated V H := onto_of_small base.2.1 ⟨r,mr⟩
  obtain ⟨R,hR⟩ := V.relate (V.app μ i) d (push p (push H (push (V.app μ i) (V.env f))))
    (fun s => ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧
      ¬ InverseBit V (s 3) (s 4) (s 5) (s 0) z)
    (by unfold InverseBit GapAt;sets16410)
  obtain ⟨g,mg,rg⟩ := select hR
    (fun q _ => IU11122.realize_observed prod.2.1 (IU11122.obs_not prod.2.1
      (inverse_observed lb prod mf base en q)))
  obtain ⟨K,_,mK,_,_,_,read⟩ := decode_roster lb prod.2.1 mg
  refine ⟨K,mK,?_⟩
  intro z u mz mu eq
  apply read _ _ mz mu
  apply (legal_read mg).mpr
  intro q
  by_cases mq : V.mem q (V.app μ i)
  · have r0 : V.mem z (V.app g q) ↔ V.mem z p ∧ ¬ InverseBit V H (V.app μ i) f q z := rg q mq z
    rw [eq,r0,and_iff_right mz,and_iff_right mq,not_not]
  exact iff_of_false (fun m => mq (((interval_full lb.1 lb.2.1 _).mp mu).2.2.1 _ m))
    (fun k => mq k.1)

theorem probe_read (lb : Leb V.toSets i b μ) (base : RayBase V i H)
    (mf : V.Map f (V.app μ i) d)
    (lo : ∀ q, V.mem q (V.app μ i) → LowerSide V i (V.app f q))
    (mx : V.mem x i) (_my : V.mem y i) (mu : V.mem u i)
    (read : LegalValue V (V.app μ i) f (V.ordered x u) y)
    (no : ∀ r, V.mem r H → ¬ LegalValue V (V.app μ i) f (V.ordered x r) y) (t) :
    V.mem t u ↔ InverseBit V H (V.app μ i) f t (V.ordered x y) := by
  have b := (legal_read mf).mp read
  constructor
  · intro hit
    obtain ⟨r,mr,tr,le⟩ := base.2.2 u mu t hit
    refine ⟨r,mr,tr,?_⟩
    by_contra fail
    apply no _ mr
    apply (legal_read mf).mpr
    intro q
    constructor
    · intro qy
      have mq := ((b _).mp qy).1
      exact ⟨mq,fun k => fail ⟨q,mq,_,_,_,rfl,qy,(mf.2 _ mq).2,k⟩⟩
    rintro ⟨mq,n⟩
    exact (b q).mpr ⟨mq,fun k => n (lo _ mq _ _ _ mx (base.1 _ mr) mu le.1 k)⟩
  rintro ⟨r,mr,tr,q,mq,_,_,_,eq,qy,k,m⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  rw [← map_at mf k] at m
  rcases cut_total (interval_cut lb.1.1 (base.1 _ mr)) (interval_cut lb.1.1 mu) with le|le
  · exact le _ tr
  exact (((b _).mp qy).2 (lo _ mq _ _ _ mx mu (base.1 _ mr) le m)).elim

theorem probe_alternatives (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ν) :
    ∃ T h C H K, SampleJoint V i b p d ρ ν T h ∧ V.mem C d ∧
      V.app ρ (omitE V p C) = V.empty ∧ RayBase V i H ∧ Meas V.toSets p d i b K ∧
      ∀ x u, V.mem x i → V.mem u i → V.atPair C x u →
        V.app K (V.app h (V.ordered x u)) = u ∨
          ∃ r, V.mem r H ∧ V.app T (V.ordered x r) = V.app T (V.ordered x u) := by
  obtain ⟨T,h,C,f,joint,mC,zC,mf,lo,val,read⟩ := joint_sampler law pr mar
  obtain ⟨H,base⟩ := ray_base law.1.1.1
  obtain ⟨K,mK,rK⟩ := inverse_probe law.1 law.2.1 mf base
  refine ⟨T,h,C,H,K,joint,mC,zC,base,mK,?_⟩
  intro x u mx mu m
  have my := (joint.1.1.2 _ ((prod_mem law.2.1.1).mpr ⟨mx,mu⟩)).1
  rw [joint.2.2.1 _ _ mx mu]
  by_cases yes : ∃ r, V.mem r H ∧
      LegalValue V (V.app μ i) f (V.ordered x r) (V.app T (V.ordered x u))
  · obtain ⟨r,mr,k⟩ := yes
    exact .inr ⟨_,mr,read _ _ ((prod_mem law.2.1.1).mpr ⟨mx,base.1 _ mr⟩) my k⟩
  exact .inl (rK _ _ ((prod_mem law.2.1.1).mpr ⟨mx,my⟩) mu
    (probe_read law.1 base mf lo mx my mu (val _ m) fun _ mr k => yes ⟨_,mr,k⟩))

end
end IU11121.Spectra.FreshRows
