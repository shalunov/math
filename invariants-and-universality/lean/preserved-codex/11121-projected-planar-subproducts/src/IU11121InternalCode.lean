import IU11121DiagramTruth
import IU11122CutBank
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- The code consists of relations on at most triples of internal natural
numbers. These bounds refer to the whole code, not one input point. -/
def PlaneCode (V : ZFCModel.{0}) (i a Q U n T A B D J C : V.obj) :=
  V.mem n V.omega ∧ V.sub T V.omega ∧ V.sub A U ∧ V.sub B U ∧
    V.sub D U ∧ V.sub J Q ∧ V.sub C Q ∧ LowerDiagram V i a Q n T A B D J C

theorem internal_code (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (ha : V.mem a d) :
    ∃ n T A B D J C, PlaneCode V i a Q U n T A B D J C := by
  obtain ⟨s,sm,h⟩ := planar_diagram bi prod sq ha
  obtain ⟨f,T,A,B,D,J,C,tb⟩ := compile_tables V i p Q sm
  exact ⟨_,T,A,B,D,J,C,(tb.mf.2 _ h.1).1,fun _ z => ((tb.full _).mp z).1,
    rel_sub tb.left cube,rel_sub tb.right cube,rel_sub tb.diff cube,
    rel_sub tb.joins sq,rel_sub tb.child sq,tb.lower sq prod.1 h⟩

def ReadsAt (V : ZFCModel.{0}) (Q n T A B D J C x y : V.obj) :=
  ∃ v, V.sub v V.omega ∧ Accepts V Q T A B D J C x y v ∧ V.mem n v

theorem PlaneCode.truth (code : PlaneCode V i a Q U n T A B D J C)
    (hx : V.mem x i) (hy : V.mem y i) :
    ReadsAt V Q n T A B D J C x y ↔ V.atPair a x y := by
  obtain ⟨⟨v,sub,hv⟩,ev⟩ := code.2.2.2.2.2.2.2 _ _ hx hy
  exact ⟨fun ⟨w,sw,mw,nw⟩ => (ev w sw mw).mp nw,fun h => ⟨v,sub,hv,(ev _ sub hv).mpr h⟩⟩

theorem code_sections (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (ha : V.mem a d) :
    ∃ n T A B D J C f, PlaneCode V i a Q U n T A B D J C ∧ V.Map f i b ∧
      ∀ x, V.mem x i → SectionAt V.toSets i a x (V.app f x) ∧
        ∀ y, V.mem y (V.app f x) ↔ V.mem y i ∧ ReadsAt V Q n T A B D J C x y := by
  obtain ⟨n,T,A,B,D,J,C,code⟩ := internal_code bi prod sq cube ha
  obtain ⟨f,mf,hf⟩ := sections bi.2.1 prod ha
  exact ⟨_,_,_,_,_,_,_,f,code,mf,fun x hx => ⟨hf _ hx,fun y => (hf x hx y).trans
    (and_congr_right fun hy => (code.truth hx hy).symm)⟩⟩

end
end IU11121.Spectra
