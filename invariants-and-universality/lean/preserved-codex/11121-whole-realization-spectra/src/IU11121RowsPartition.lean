import IU11121RowsTestCells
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


theorem cells_for_tests (sig : Sigma V.toSets p d) (tests : FiniteSubset V.toSets S d) :
    ∃ D, CellFamily V d D ∧ FiniteSet V D ∧ (∀ z, SomeCell V D z ↔ V.mem z p) ∧
      ∀ a, V.mem a S → ∃ J, V.sub J D ∧ ∀ z, SomeCell V J z ↔ V.mem z a := by
  obtain ⟨K,space⟩ := V.map_space S V.two
  obtain ⟨D,hD⟩ := V.cut d (push K (push p (push S (V.env V.one))))
    (fun s => ∃ q, V.mem q (s 1) ∧ PatternEvent V (s 2) (s 3) q (s 4) (s 0))
    (by unfold PatternEvent;sets16410)
  have read (a) : V.mem a D ↔ V.mem a d ∧ ∃ q, V.mem q K ∧ PatternEvent V p S q V.one a := hD _
  have sub : V.sub D d := fun _ m => ((read _).mp m).1
  have close (a z t) (ma : V.mem a D) (mz : V.mem z a) (mt : V.mem t a) :
      ∀ A, V.mem A S → (V.mem z A ↔ V.mem t A) := by
    obtain ⟨_,_,_,eq⟩ := (read _).mp ma
    exact fun A m => (((eq _).mp mz).2 A m).trans (((eq _).mp mt).2 A m).symm
  have cover (z) : SomeCell V D z ↔ V.mem z p := by
    refine ⟨fun ⟨_,m,h⟩ => event_subset sig (sub _ m) _ h,fun m => ?_⟩
    obtain ⟨q,mq,val⟩ := event_pattern V S z
    obtain ⟨a,ma,eq⟩ := pattern_event sig tests q
    exact ⟨_,(read _).mpr ⟨ma,q,(space _).mpr mq,eq⟩,(eq _).mpr ⟨m,val⟩⟩
  refine ⟨D,⟨sub,?_⟩,?_,cover,?_⟩
  · intro a a' ma ma' ne z mz mz'
    apply ne
    obtain ⟨_,q,_,eq⟩ := (read _).mp ma
    obtain ⟨_,q',_,eq'⟩ := (read _).mp ma'
    apply V.laws.ext
    intro w
    rw [eq,eq']
    exact and_congr_right fun _ => forall_congr' fun A => imp_congr_right fun m =>
      iff_congr Iff.rfl ((((eq _).mp mz).2 _ m).symm.trans (((eq' _).mp mz').2 _ m))
  · obtain ⟨T,hT⟩ := V.relate D K (push p (push S (V.env V.one)))
      (fun z => PatternEvent V (z 2) (z 3) (z 1) (z 4) (z 0)) (by unfold PatternEvent;sets16410)
    refine finite_of_bound (disjoint_codes hT (fun _ m => ((read _).mp m).2) ?_)
      (finite_space tests.2 space)
    intro a a' q _ _ _ h k
    exact V.laws.ext _ _ fun z => (h z).trans (k z).symm
  intro a ma
  obtain ⟨J,hJ⟩ := V.cut D (V.env a) (fun s => V.sub (s 0) (s 1)) (by sets16410)
  refine ⟨J,fun _ m => ((hJ _).mp m).1,fun z => ?_⟩
  constructor
  · exact fun ⟨_,m,h⟩ => ((hJ _).mp m).2 _ h
  intro mz
  obtain ⟨t,mt,hit⟩ := (cover z).mpr (event_subset sig (tests.1 _ ma) _ mz)
  exact ⟨_,(hJ _).mpr ⟨mt,fun w m => (close _ _ _ mt hit m _ ma).mp mz⟩,hit⟩

end
end IU11121.Spectra.FreshRows
