import IU11121RowsLevel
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


theorem inc_lower (law : Law V i b μ p d ρ)
    (mf : V.Map f V.omega d) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (bal : ∀ n, V.mem n V.omega → Balance V i b μ ρ (V.app f n)) :
    Compare V true i b μ ρ a := by
  intro u v e t mu mv h k cmp q hit
  have pr := law.1.2.1
  have ma := law.2.1.2.1.2.2.2 _ _ mf un
  have px := law.2.2.2.1 _ _ _ mu mv k
  obtain ⟨α,β,ha,hb,rfl⟩ := read_pos (px.2.2.1.2.1 _ hit).1
  obtain ⟨M,hm,lt⟩ := (px.2.2.2 _ _ ha hb).mp hit
  have hu : V.mem (frac (idx V (V.app μ u) M) M) (V.app μ u) := by
    rcases below_grid px.1 hm with eq|m
    · rw [eq,zero_mul,zero_mul] at lt
      exact ((N.nonneg _).not_gt lt).elim
    exact m
  have hv : V.mem (frac (idx V (V.app μ v) M) M) (V.app μ v) := by
    rcases below_grid px.2.1 hm with eq|m
    · rw [eq,mul_zero,zero_mul] at lt
      exact ((N.nonneg _).not_gt lt).elim
    exact m
  obtain ⟨l,r,ml,mr,rv,sub⟩ := ray_under law.1 mv hv
  obtain ⟨n,w,mn,mw,wu,wm,cmp'⟩ := inc_level law mf inc un mu hu
    (fun x s mx hs => cmp x s mx hs _ rv)
  obtain ⟨z,mz,hz⟩ := panel_event law (mf.2 _ mn).1 mw
  obtain ⟨y,ky⟩ := V.cartesian w l
  have py := law.2.2.2.1 _ _ _ mw ml ky
  have le : V.sub (V.app ρ y) (V.app ρ z) := by
    apply bal n mn true _ _ _ _ mw ml hz ky
    intro x s mx hs
    exact sub s (section_measured law (mf.2 _ mn).1 (event_subset pr.1 mw _ mx) hs) (cmp' _ _ mx hs)
  have ze : V.sub z e := by
    intro j m
    obtain ⟨hj,x,y,rfl,mx⟩ := (hz _).mp m
    exact (panel_read h _ _).mpr ⟨(un _).mpr ⟨_,mn,hj⟩,wu _ mx⟩
  have grow := (mul_le_mul_of_nonneg_right (below_max py.1 hm wm)
    (N.nonneg (idx V (V.app μ v) M))).trans
      (mul_le_mul_of_nonneg_left (below_max py.2.1 hm mr) (N.nonneg _))
  exact IU11122.measure_mono law.2.2.1 mz (panel_measured law ma mu h) ze _
    (le _ ((py.2.2.2 _ _ ha hb).mpr ⟨M,hm,lt.trans_le (mul_le_mul_of_nonneg_right grow hb.le)⟩))

theorem inc_balance (law : Law V i b μ p d ρ)
    (mf : V.Map f V.omega d) (inc : Inc V.toSets f) (un : UnionSeq V.toSets f a)
    (bal : ∀ n, V.mem n V.omega → Balance V i b μ ρ (V.app f n)) :
    Balance V i b μ ρ a := by
  intro rev
  cases rev
  · exact inc_upper law mf inc un bal
  exact inc_lower law mf inc un bal

theorem section_comparison (law : Law V i b μ p d ρ) (ma : V.mem a d) :
    Balance V i b μ ρ a := by
  obtain ⟨T,hT⟩ := balance_set law
  have sig := law.2.1.2.1
  have td : V.sub T d := fun _ m => ((hT _).mp m).1
  have st : Strips V i b d T := by
    refine ⟨td,fun u v mu hv => (hT _).mpr ⟨law.2.1.2.2.1 _
        ⟨_,_,law.1.2.1.1.2.1,mu,hv⟩,cylinder_balance law mu hv⟩,?_⟩
    intro u x y t mu mx my mt sp
    exact (hT _).mpr ⟨mt,splice_balance law mu (td _ mx) (td _ my) mt sp
      ((hT _).mp mx).2 ((hT _).mp my).2⟩
  have mc : MonotoneFamily V d T := by
    refine ⟨td,?_⟩
    intro f mf
    have mfd := codomain mf td
    have bf (n) (mn : V.mem n V.omega) := ((hT _).mp (mf.2 _ mn).1).2
    constructor
    · intro t inc un
      exact (hT _).mpr ⟨sig.2.2.2 _ _ mfd un,inc_balance law mfd inc un bf⟩
    intro t dec inf
    have mt := infimum_event sig mfd inf
    obtain ⟨w,dw⟩ := difference V.laws p t
    obtain ⟨g,mg,ev,_,ig,_,ug⟩ := dual_sequence sig mfd
    have bg := inc_balance law mg (ig dec) (ug _ _ dw inf)
      (fun n mn => dual_balance law (mfd.2 _ mn).1 (ev _ mn) (bf _ mn))
    exact (hT _).mpr ⟨mt,dual_balance law (sig.2.2.1 _ _ _ sig.2.1 mt dw)
      (double_diff (event_subset sig mt) dw) bg⟩
  exact ((hT _).mp (strip_induction law.1.2.1.1 law.2.1 mc st _ ma)).2

end
end IU11121.Spectra.FreshRows
