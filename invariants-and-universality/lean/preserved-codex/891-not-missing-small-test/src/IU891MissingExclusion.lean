import IU891MissingDetection
import IU891MixtureDominance

/-! The category-before-random inversion of §8.9.1. The sampling law
    supplies both the fair law for the ordered prefix and the single
    dominating output law used in the second arm of §8.9.2. -/
open IU823FO IU881 IU881.Freeze Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode encode_inj)
open IU.SmallTests (MapTo Get HasBoth MeagerIn Thin ManyThin Probability Prefix
  Large Child Miss OuterNull NullBorel Avoids CountableIn SecondGood VerticalNull CoversSecond)
open IU821FO (AllOpen Dense Borel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Missing
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {μ ν A B G H L R F x y r t p g q : M.obj}
variable {W T : Word M} {i n k b s : N M} {z v w C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {a : Γ → M.obj} {u : Γ → Real M}

/-- The native test at any actual supplier row and any target base.
    Its two conclusions use the identical separated relation. -/
theorem small_test (ad : AD M) (cat : W.cat k) (lt : b < k) (site : W.site b s.v)
    (sections : IU882.Big M (wordLaw W.w k) (fun p => Stable (Ordered.sectionAt W.w k g p)))
    (baseReal : Real M) :
    ∃ L, NullOutputs baseReal L ∧ PrefixDetection W b k s.v g L := by
  obtain ⟨μ,D,mix,ν,⟨coin,prob,_,_,_,_,push⟩,dom⟩ :=
    Mixture.oracle_mixture_law ad baseReal
  obtain ⟨L,B,_,big,rep,thin⟩ := uniform_reps ad coin (le_of_lt cat.1) sections
  have pref := scheduled W k prob
  have avoid := row_avoids_countable ad coin site.2.1 lt s
  obtain ⟨R,vert,cover⟩ := IU892Transfer.second_arm (zf M) (omega M)
    (graph_cantor M) (timed_ad M ad) pref (arrow_power k.v (bits M))
    (cross_product (histories k) (bits M)) (rep_map (histories k) L) thin
    (rowGraph k b s) ν (row_map k b s) avoid push.1
  exact ⟨rawRelation R,vertical_outputs dom vert,
    prefix_detection_of_cover ad coin cat lt site big rep cover⟩

end IU891.Timed.Missing

namespace IU891.Ordered
universe u
set_option autoImplicit false
variable {M : Model.{u}} {W T : Word M} {F : M.obj}

/-- Exclude precisely the missing-test witness on the original words. -/
theorem not_MissingSmallTest (ad : IU823FO.AD M) : ¬ MissingSmallTest W T F := by
  rintro ⟨i,j,t,_,_,_,cat,lt,site,_,_,sections,absent⟩
  exact absent (IU891.Timed.Missing.small_test
    (g:=categoryShort W T F i) ad cat lt site sections (T.par j t))

end IU891.Ordered
