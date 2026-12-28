import IU11121RowsBorelSections
import IU11122SplitSum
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


def Transport (V : ZFCModel.{0}) (i b μ ν g : V.obj) :=
  Meas V.toSets i b i b g ∧
    ∀ a, V.mem a b → ∃ e, V.mem e b ∧ Pre V.toSets i g a e ∧ V.app μ e = V.app ν a

theorem monotone_sampler (l : Leb V.toSets i b μ) (pr : Probability V.toSets i b ν) :
    ∃ g, Transport V i b μ ν g ∧ ∀ x y, V.mem x i → V.mem y i → V.sub x y →
      V.sub (V.app g x) (V.app g y) := by
  obtain ⟨f,mf,idn⟩ := same_map pr.1
  obtain ⟨r,tab⟩ := ray_table l.1 mf
  obtain ⟨T,hT⟩ := V.relate i i (push i (push r (V.env ν)))
    (fun z => Quantile V (z 2) (z 3) (z 4) (z 0) (z 1)) (by unfold Quantile LT;sets16410)
  obtain ⟨g,mg,ev⟩ := select hT (fun _ m => quantile_point l pr tab m)
  have law := quantile_law l pr mf tab mg ev
  refine ⟨g,⟨law.1,?_⟩,?_⟩
  · intro a ma
    have sub := (V.laws.power_spec _ _).mp (pr.1.1 _ ma)
    apply law.2 a a ma ma
    intro z
    exact ⟨fun m => ⟨sub _ m,by rw [idn _ (sub _ m)];exact m⟩,fun h => idn _ h.1 ▸ h.2⟩
  intro x y mx my sub
  by_contra no
  have gx := (mg.2 _ mx).1
  have gy := (mg.2 _ my).1
  have less : LT V.toSets (V.app g y) (V.app g x) :=
    ⟨(cut_total (interval_cut l.1.1 gy) (interval_cut l.1.1 gx)).resolve_right no,
      fun eq => no (by rw [eq];exact fun _ h => h)⟩
  have high := ((quantile_iff pr tab).mp (ev _ my) _ gx).mp less
  exact (((quantile_iff pr tab).mp (ev _ mx) _ gx).mpr (strict_right sub high)).2 rfl

theorem diffuse_injection (l : Leb V.toSets i b μ) (pr : Probability V.toSets i b ν)
    (na : Atomless V.toSets i ν) : ∃ g, Transport V i b μ ν g ∧ V.InjOn g i := by
  obtain ⟨g,tr,mono⟩ := monotone_sampler l pr
  have mg := tr.1.1
  have pb := l.2.1
  have strict (x y) (mx : V.mem x i) (my : V.mem y i) (lt : LT V.toSets x y)
      (eq : V.app g x = V.app g y) : False := by
    obtain ⟨a,ra⟩ := ray_at V i x
    obtain ⟨d,rd⟩ := ray_at V i y
    have ma := l.1.2.2.1 _ ⟨_,mx,ra⟩
    have md := l.1.2.2.1 _ ⟨_,my,rd⟩
    have ad : V.sub a d := fun z h =>
      (rd z).mpr ⟨((ra _).mp h).1,strict_left ((ra _).mp h).2 lt.1⟩
    obtain ⟨w,dif⟩ := difference V.laws d a
    obtain ⟨mw,sum⟩ := difference_law pb md ma ad dif
    have gx := (mg.2 _ mx).1
    obtain ⟨e,me,pre,read⟩ := tr.2 _ (singleton_event l.1 gx)
    have we : V.sub w e := by
      intro z mz
      obtain ⟨hit,no⟩ := (dif z).mp mz
      obtain ⟨mi,zy⟩ := (rd z).mp hit
      have xz : V.sub x z := by
        rcases cut_total (interval_cut l.1.1 mx) (interval_cut l.1.1 mi) with h|h
        · exact h
        by_contra bad
        exact no ((ra _).mpr ⟨mi,h,fun m => bad (by rw [m];exact fun _ k => k)⟩)
      have low := mono x z mx mi xz
      rw [eq] at low
      exact (pre _).mpr ⟨mi,(singleton_iff V.laws _ _).mpr
        ((sub_eq (V := V) (mono z y mi my zy.1) low).trans eq.symm)⟩
    have sm := IU11122.measure_mono pb mw me we
    rw [read,na _ gx] at sm
    have zero := sub_eq (V := V) sm (fun _ m => (V.laws.empty_spec _ m).elim)
    rw [l.2.2 _ _ mx ra,l.2.2 _ _ my rd,zero] at sum
    exact lt.2 (IU11122.add_no_charge sum)
  refine ⟨g,tr,?_⟩
  intro x y mx my eq
  by_contra ne
  rcases cut_total (interval_cut l.1.1 mx) (interval_cut l.1.1 my) with h|h
  · exact strict _ _ mx my ⟨h,ne⟩ eq
  exact strict _ _ my mx ⟨h,Ne.symm ne⟩ eq.symm

end
end IU11121.Spectra.FreshRows
