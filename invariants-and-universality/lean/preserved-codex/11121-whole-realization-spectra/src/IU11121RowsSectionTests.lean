import IU11121RowsMeshDifference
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


def SectionQuery (V : ZFCModel.{0}) (i μ a q s : V.obj) :=
  ∀ x, V.mem x s ↔ V.mem x i ∧ ∃ t v, SectionAt V.toSets i a x t ∧
    V.atPair μ t v ∧ V.mem q v

def SectionTests (V : ZFCModel.{0}) (i b μ a : V.obj) :=
  ∀ q, ∃ s, V.mem s b ∧ SectionQuery V i μ a q s

theorem section_query_iff (wt : Weights V i b μ p d ρ a f g w) :
    SectionQuery V i μ a q s ↔ ∀ x, V.mem x s ↔ V.mem x i ∧ V.mem q (V.app g x) := by
  obtain ⟨_,mg⟩ := wt.1.1.2.1.2.1
  refine forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun mx => ?_)
  obtain ⟨sec,eq,_⟩ := wt.2.2.2.2.1 x mx
  rw [eq]
  constructor
  · rintro ⟨t,v,h,m,z⟩
    rw [← section_eq h sec,map_at mg m]
    exact z
  exact fun hit => ⟨_,_,sec,(mg.2 _ (wt.2.2.1.2 _ mx).1).2,hit⟩

theorem section_tests_iff (wt : Weights V i b μ p d ρ a f g w) :
    SectionTests V i b μ a ↔ CutTests V i b g :=
  forall_congr' fun _ => exists_congr fun _ => and_congr Iff.rfl (section_query_iff wt)

theorem difference_tests (law : Law V i b μ p d ρ)
    (ma : V.mem a d) (mt : V.mem t d) (sub : V.sub t a) (dif : Diff V.toSets a t e)
    (ta : SectionTests V i b μ a) (tt : SectionTests V i b μ t) : SectionTests V i b μ e := by
  have pr := law.1.2.1
  obtain ⟨A,F,_,hA⟩ := weigh law ma
  obtain ⟨B,G,_,hB⟩ := weigh law mt
  obtain ⟨C,L,_,hC⟩ := weigh law (law.2.1.2.1.2.2.1 _ _ _ ma mt dif)
  obtain ⟨_,mf⟩ := hA.2.2.2.1
  obtain ⟨_,mg⟩ := hB.2.2.2.1
  obtain ⟨_,ml⟩ := hC.2.2.2.1
  apply (section_tests_iff hC).mpr
  apply mesh_difference pr.1 mg mf ml ((section_tests_iff hB).mp tt) ((section_tests_iff hA).mp ta)
  intro x mx
  obtain ⟨sa,ea,ca⟩ := hA.2.2.2.2.1 _ mx
  obtain ⟨sb,eb,cb⟩ := hB.2.2.2.2.1 _ mx
  obtain ⟨sc,ec,cc⟩ := hC.2.2.2.2.1 _ mx
  have ba : V.sub (V.app B x) (V.app A x) := by
    intro z m
    obtain ⟨n,h⟩ := (sb z).mp m
    exact (sa _).mpr ⟨n,sub _ h⟩
  have diff : Diff V.toSets (V.app A x) (V.app B x) (V.app C x) := by
    intro z
    rw [sc,sb,sa,dif]
    tauto
  refine ⟨cb,cc,ca,?_⟩
  rw [eb,ec,ea]
  exact (difference_law pr (hA.2.2.1.2 _ mx).1 (hB.2.2.1.2 _ mx).1 ba diff).2

theorem rectangle_tests (law : Law V i b μ p d ρ) (ma : V.mem a b) (mt : V.mem t b)
    (box : ProdSet V.toSets a t e) : SectionTests V i b μ e := by
  have pr := law.1.2.1
  obtain ⟨f,g,_,wt⟩ := weigh law (law.2.1.2.2.1 _ ⟨_,_,ma,mt,box⟩)
  apply (section_tests_iff wt).mpr
  intro q
  have rd (x) (mx : V.mem x i) : V.mem q (V.app g x) ↔ V.mem x a ∧ V.mem q (V.app μ t) := by
    obtain ⟨sec,eq,_⟩ := wt.2.2.2.2.1 _ mx
    rw [eq]
    by_cases hit : V.mem x a
    · have sub := (V.laws.power_spec _ _).mp (pr.1.1 _ mt)
      have same : V.app f x = t := V.laws.ext _ _ fun z => by
        rw [sec,prod_mem box,and_iff_right hit]
        exact ⟨And.right,fun h => ⟨sub _ h,h⟩⟩
      rw [same,and_iff_right hit]
    have no : V.app f x = V.empty := V.laws.ext _ _ fun z => by
      rw [sec,prod_mem box]
      exact iff_of_false (fun h => hit h.2.1) (V.laws.empty_spec _)
    rw [no,pr.2.2.2.1]
    exact iff_of_false (V.laws.empty_spec _) (fun h => hit h.1)
  by_cases high : V.mem q (V.app μ t)
  · refine ⟨a,ma,fun x => ?_⟩
    have sub := (V.laws.power_spec _ _).mp (pr.1.1 _ ma)
    exact ⟨fun h => ⟨sub _ h,(rd _ (sub _ h)).mpr ⟨h,high⟩⟩,fun h => ((rd _ h.1).mp h.2).1⟩
  exact ⟨_,sigma_empty pr.1,fun x =>
    iff_of_false (V.laws.empty_spec _) (fun h => high ((rd _ h.1).mp h.2).2)⟩

end
end IU11121.Spectra.FreshRows
