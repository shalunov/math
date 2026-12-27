import IU891MissingReadback
import IU891RandomLeaf

/-! Test the failure of the native nested event. The two ultrafilter
    decisions keep the earlier prefix outside the category quantifier.
    Only the negative prefix is transferred to the small-tests tower. -/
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

theorem negative_prefix (cat : W.cat k) (h : ¬ PrefixDetection W b k s.v g L) :
    IU882.Big M (wordLaw W.w k) (fun p => IU882.Comeager M (fun y =>
      ¬ Detect M L (read M (Ordered.sectionAt W.w k g p) (IU882.cls y))
        (read M (read M p b.v) s.v))) := by
  let P := fun p x => Detect M L (read M (Ordered.sectionAt W.w k g p) x)
    (read M (read M p b.v) s.v)
  have inner (p : M.obj) : D (base M) (P p) :=
    detectD L ((V.const _).rd (V.root M)) (V.const _)
  have outer : D (base M) (fun p => IU882.Big M (law W.w k) (P p)) := by
    apply IU882.dBig
    exact detectD L ((sectionV _ _ _ (V.root M).up).rd (V.last _))
      (((V.root M).up.rd (V.const _)).rd (V.const _))
  have prefixLaw := wordUltra (valid_le W.valid (le_of_lt cat.1))
  have neg := (prefixLaw.decide outer).resolve_left h
  apply prefixLaw.mono neg
  intro p _ fail
  have miss := ((W.valid k cat.1).2.decide (inner p)).resolve_left fail
  exact (cat_event (W.category k cat.1 cat.2) (inner p).neg).mp miss

theorem prefix_detection_of_cover (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (cat : W.cat k) (lt : b < k) (site : W.site b s.v)
    (big : Large (schedule W k μ) k.v B (bits M) M.omega)
    (rep : ∀ x, MapTo x k.v (bits M) → M.mem x B →
      Represents (atHistory W k g x) (assigned L x))
    (cover : CoversSecond (schedule W k μ) k.v (repTest (histories k) L)
      (rowGraph k b s) R (bits M) M.omega) :
    PrefixDetection W b k s.v g (rawRelation R) := by
  by_contra absent
  obtain ⟨A,ha,negative⟩ := negative_prefix cat absent
  have pref := scheduled W k (as_probability (graph_cantor M) hm.1)
  obtain ⟨C,hc,covers⟩ := cover
  obtain ⟨D,hd,cd⟩ := Uniform.meet_two ad pref big hc
  obtain ⟨U,hu,both⟩ := Uniform.meet_two ad pref hd (passed_large hm (le_of_lt cat.1) ha)
  obtain ⟨x,hx,h⟩ := RandomBank.leaf pref hu
  obtain ⟨dx,passedX⟩ := both x hx h
  obtain ⟨bx,cx⟩ := cd x hx dx
  exact one_leaf lt site hx (rep x hx bx) ((covers x hx).mp cx)
    (negative _ ((passed_end W A hx).mp passedX))

end IU891.Timed.Missing
