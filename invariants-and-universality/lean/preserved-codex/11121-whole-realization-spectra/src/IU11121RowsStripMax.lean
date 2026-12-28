import IU11121RowsStripLimits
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


theorem ordered_max (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (tot : FullOrder V i L) (mz : V.mem z d) :
    ∃ a, V.mem a d ∧ SortedRows V i L a ∧ StripLE V e ρ a ν z ∧
      ∀ t, V.mem t d → SortedRows V i L t → StripLE V e ρ t ν z →
        V.app ρ (omitE V t a) = V.empty := by
  have al := sigma_field pr.1
  have cr := probability_charge law.2.2.1
  have cn := probability_charge pr
  obtain ⟨D,hD⟩ := V.cut d (push i (push L (push e (push ρ (push ν (V.env z))))))
    (fun s => SortedRows V (s 1) (s 2) (s 0) ∧ RawStrip V (s 3) (s 4) (s 0) (s 5) (s 6))
    (by unfold SortedRows RawStrip Intersection;sets16410)
  have read (a) : V.mem a D ↔ V.mem a d ∧ SortedRows V i L a ∧ StripLE V e ρ a ν z :=
    (hD _).trans (and_congr_right fun m => and_congr_right fun _ => strip_read al cr cn ed m mz)
  have sub : V.sub D d := fun _ m => ((read _).mp m).1
  have init : V.mem V.empty D := by
    refine (read _).mpr ⟨inE al,fun _ _ _ _ _ _ _ k => (V.laws.empty_spec _ k).elim,?_⟩
    intro u _
    have eq : meetE V u V.empty = V.empty := V.laws.ext _ _ fun x =>
      (onM _ _ _ _).trans (and_iff_right_of_imp fun m => (V.laws.empty_spec _ m).elim)
    rw [eq,charge_zero al cr]
    exact amount_nonneg _
  have join (a t y) (ma : V.mem a D) (mt : V.mem t D) (un : UnionOf V.toSets a t y) :
      V.mem y D := by
    obtain ⟨ma,sa,ha⟩ := (read _).mp ma
    obtain ⟨mt,st,ht⟩ := (read _).mp mt
    refine (read _).mpr ⟨al.2.2.2 _ _ _ ma mt un,?_,?_⟩
    · intro x v w mx mv mw vw hit
      exact (un _).mpr (((un _).mp hit).imp
        (sa x v w mx mv mw vw) (st x v w mx mv mw vw))
    rw [show y = joinE V a t from V.laws.ext _ _ fun x => (un _).trans (onJ _ _ _ x).symm]
    exact strip_join law pr be se ed tot mz ma mt sa st ha ht
  have cl : UnionClosed V d D := by
    refine ⟨sub,init,?_⟩
    intro f a mf un
    obtain ⟨g,mg,ig,rg⟩ := prefix_maps mf join
    have ug := prefix_un mf un rg
    refine (read _).mpr ⟨pr.1.2.2.2 _ _ (codomain mf sub) un,?_,
      strip_inc law.2.2.1 ed (codomain mg sub) ig ug
        fun n mn => ((read _).mp (mg.2 _ mn).1).2.2⟩
    intro x v w mx mv mw vw hit
    obtain ⟨n,mn,k⟩ := (un _).mp hit
    exact (un _).mpr ⟨n,mn,((read _).mp (mf.2 _ mn).1).2.1 x v w mx mv mw vw k⟩
  obtain ⟨a,ma,top⟩ := maximal_event law.2.2.1 cl
  obtain ⟨md,sa,ha⟩ := (read _).mp ma
  refine ⟨a,md,sa,ha,?_⟩
  intro t mt st ht
  have mj := join _ _ _ ma ((read _).mpr ⟨mt,st,ht⟩) (onJ _ _ _)
  have sj : V.sub a (joinE V a t) := fun _ m => (onJ _ _ _ _).mpr (.inl m)
  have eq := sub_eq (V := V) (IU11122.measure_mono law.2.2.1 md (sub _ mj) sj) (top _ mj)
  apply quiet_step law.2.2.1 md (sub _ mj) sj eq
  intro x
  rw [onJ,onO]
  tauto

end
end IU11121.Spectra.FreshRows
