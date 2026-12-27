import ClassGraph1796

/-! The map from the integral obstruction into its completed rational
span. Its value on any representative is the image of that integral
word. Every sufficiently close word gives the original neighbourhood. -/
noncomputable section
namespace IU1796.WordHost
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension UniformSpace
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector IU1796.Groups
open ZeroQuot
universe u
attribute [local instance] realSpace restricted codedSpace
variable {M : Hull.{u}} {G : Generic M C.{u}} {V : Field.{u}} {F : Subfield ℝ}
  {h : Selector.Closed M} {k : ClosedWords M}
  {hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x} {pw : PowClosed G} {p : F} {hp : 2 < p}
  {a : Selector.Row.{u}} {d : Local M (tests V)}

def Bridge (k : ClosedWords M) (s : Base G d) (H : Selector.Host h G hf pw p hp a) : Prop :=
  letI := s.basis.topology
  ∃ i : Points G d →* Multiplicative H.T, IsEmbedding i ∧ Function.Injective i ∧
    Own M (classGraph V a) ∧
    (∀ x : Points G d, ∀ w, ∀ hw : Has M w, Same G x.raw (cls V w) →
      (i x).toAdd.val = (H.π (liftWord k w hw) : Completion H.E)) ∧
    (∀ x : Points G d, ∀ j : Trace M Label.{u},
      x ∈ Points.U G d j ↔ ‖(i x).toAdd‖ < (eps (levels j.val)).val) ∧
    ∀ x : Points G d, ∀ z, Own M z →
      (In G (pair x.raw z) (classGraph V a) ↔ StreamPoint H.P (i x).toAdd.val z)

theorem integral_embedding (V : Field.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Selector.Closed M, ∀ k : ClosedWords M,
      ∀ (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) (p : F)
        (hp : 2 < p) (a : Selector.Row.{u}), Has M a → ∀ H : Selector.Host h G hf pw p hp a,
        ExactBalls G V k H.π → ∀ (d : Local M (tests V)) (s : Base G d), Bridge k s H := by
  have t := graph_read V
  unfold Truth at t
  filter_upwards [classes V,input_iff.{u,u},diagonalS fun a => (own (classGraph V a)).and
    (diagonal fun x => diagonal (t a x))]
    with M cl inp gr G h k F hf pw p hp a ha H balls d s
  let _ := s.basis.topology
  obtain ⟨j,read,b⟩ := add_map (cl G) d balls
  have hj := embedding k s j b
  obtain ⟨dense,_⟩ := H.complete.2.1
  let incl : H.E →+ H.T :=
    { toFun := fun x => ⟨_,dense x⟩
      map_zero' := Subtype.ext Completion.coe_zero
      map_add' := fun x y => Subtype.ext (Completion.coe_add x y) }
  have he : IsEmbedding incl :=
    Completion.coe_isometry.isEmbedding.codRestrict (H.T : Set (Completion H.E)) dense
  let i := (AddMonoidHom.toMultiplicative incl).comp j
  have emb : IsEmbedding i := he.comp hj
  have e (x : Points G d) (w) (hw : Has M w) (r : Same G x.raw (cls V w)) :
      (i x).toAdd.val = (H.π (liftWord k w hw) : Completion H.E) :=
    congrArg (fun c : H.E => (c : Completion H.E)) (read x w hw r)
  refine ⟨i,emb,emb.injective,(gr _ ha).1,e,?_,?_⟩
  · intro x l
    change x ∈ Points.U G d l ↔ ‖((j x).toAdd : Completion H.E)‖ < _
    rw [Completion.norm_coe]
    exact b x l
  · intro x z hz
    apply ((gr _ ha).2 _ x.owned _ hz G).trans
    rw [inp G H.E H.P _ z]
    constructor
    · rintro ⟨w,hw,r,y,o,t'⟩
      refine ⟨y,o,?_⟩
      rw [e x w hw r]
      exact (reads_image H.form H.desc k w hw y).mp t'
    · rintro ⟨y,o,t'⟩
      obtain ⟨w,hw,r⟩ := (cl G).rep _ x.owned x.full
      rw [e x w hw r] at t'
      exact ⟨w,hw,r,y,o,(reads_image H.form H.desc k w hw y).mpr t'⟩

end IU1796.WordHost
