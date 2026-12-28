import IU11121RowsClip
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem inverse_law (lb : Leb V.toSets i b μ)
    (pr : Probability V.toSets i b ν) (na : Atomless V.toSets i ν) :
    ∃ g f, Transport V i b μ ν g ∧ Meas V.toSets i b i b f ∧
      ∀ x, V.mem x i → V.app f (V.app g x) = x := by
  obtain ⟨g,tr,mono⟩ := monotone_sampler lb pr
  have mg := tr.1.1
  obtain ⟨h,mh,idn⟩ := same_map pr.1
  obtain ⟨r,tab⟩ := ray_table lb.1 mh
  obtain ⟨T,mv⟩ := pr.2.1
  obtain ⟨k,mk,read⟩ := IU11122.compose_internal tab.2.1 mv
  have mon : MonotoneCuts V i T k := by
    refine ⟨mk,fun x mx => ?_,?_⟩
    · rw [read x mx]
      exact pr.2.2.1 _ (tab.2.1.2 _ mx).1
    intro x y mx my le
    rw [read _ mx,read _ my]
    exact IU11122.measure_mono pr (tab.2.1.2 _ mx).1 (tab.2.1.2 _ my).1 (ray_incl tab mx my le)
  obtain ⟨f,mf,clip⟩ := clip_to_interval lb mon
  refine ⟨_,_,tr,mf,?_⟩
  intro x mx
  have gx := (mg.2 _ mx).1
  obtain ⟨a,ma,pa,eq⟩ := tr.2 _ (tab.2.1.2 _ gx).1
  obtain ⟨N,mN,pN,zN⟩ := tr.2 _ (singleton_event lb.1 gx)
  rw [na _ gx] at zN
  obtain ⟨w,ray⟩ := ray_at V i x
  have mw := lb.1.2.2.1 _ ⟨_,mx,ray⟩
  have mass : V.app k (V.app g x) = x := by
    rw [read _ gx,← eq,← lb.2.2 x w mx ray]
    apply sub_eq (V := V)
    · apply IU11122.measure_mono lb.2.1 ma mw
      intro y m
      obtain ⟨my,hit⟩ := (pa _).mp m
      obtain ⟨yi,lt⟩ := (tab.2.2 _ gx _).mp hit
      rw [idn _ yi] at lt
      exact (ray _).mpr ⟨my,by
        by_contra bad
        exact strict_no lt (mono _ _ mx my ((reverse_cut (interval_cut lb.1.1 my)
          (interval_cut lb.1.1 mx)).mp bad))⟩
    apply IU11122.measure_le_off_patch lb.2.1 mw ma mN zN
    intro y my no hit
    have gy := (mg.2 _ my).1
    refine (pa _).mpr ⟨my,(tab.2.2 _ gx _).mpr ⟨gy,?_⟩⟩
    rw [idn _ gy]
    exact ⟨mono _ _ my mx ((ray _).mp hit).2.1,fun e =>
      no ((pN _).mpr ⟨my,(singleton_iff V.laws _ _).mpr e⟩)⟩
  exact (clip _ gx (mass.symm ▸ mx)).trans mass

theorem conditioned_atomless (bi : BorelI V.toSets i b) (pr : Probability V.toSets i b μ)
    (na : Atomless V.toSets i μ) (cond : Conditioned V i b μ r ν) :
    Atomless V.toSets i ν := by
  intro x mx
  have ms := singleton_event bi mx
  obtain ⟨t,ht⟩ := intersection V.laws (V.singleton x) r
  by_cases m : V.mem x r
  · have eq : t = V.singleton x := V.laws.ext _ _ fun z => (ht _).trans
      ⟨And.left,fun hz => ⟨hz,((singleton_iff V.laws _ _).mp hz).symm ▸ m⟩⟩
    exact (cond.2 _ _ ms ht).2.mpr (by rw [eq,na _ mx])
  have eq : t = V.empty := empty_bound (V := V) (fun z hz =>
    (m (((singleton_iff V.laws _ _).mp ((ht _).mp hz).1) ▸ ((ht _).mp hz).2)).elim)
  exact (cond.2 _ _ ms ht).2.mpr (by rw [eq,pr.2.2.2.1])

end
end IU11121.Spectra.FreshRows
