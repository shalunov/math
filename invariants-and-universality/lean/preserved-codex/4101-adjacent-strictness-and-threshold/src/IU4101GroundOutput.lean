import IU4101GroundAddresses
set_option autoImplicit false
set_option relaxedAutoImplicit false
open IU16410 IU823FO IU4101Fusion IU4101RawPayload IU4101ADRecoding
open IU4101Dictionary IU4101DictionaryInitial IU4101ProductRows IU4101Cantor
open IU4101Chart IU4101ActualRelative IU222FO.ActualRelative
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU4101CodedForce.Ground
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {p : Real M} {b c T A₀ L O g : M.obj}
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def chartReal (F i y : M.obj) := view M (read M (read M F i) y)

variable (s : Setting M) (P : PresentationIn s p b c T A₀ L O)

/-- Recover the original column coding on the given inner dictionary.
The target tests are identified via the actual presentation's read map. -/
theorem chart_tests (chart : FixedTarget s c T) :
    ∃ F, RowRecursion P.H.a P.H.L P.H.C F ∧
      ∀ y, IU4102.row P.H.C P.c₀ y → ∀ k : N (inner p),
        IU4102.row P.U k.v y ↔ Canonical k ∧ Fits (chartReal F P.c₀ y) k := by
  let J := inclusion p
  obtain ⟨K,Y,rk,yr,_,_,tests⟩ := chart
  have oa : IU4102.ord (J.i P.H.a) := P.H.height.symm ▸ s.trees.height
  have tw : IU4102.tower M.omega (J.i P.H.a) (J.i P.H.L) s.C s.E s.Q := by
    rw [P.H.height,P.H.steps]; exact s.tower
  have lad : IU4102.ladder M.omega (J.i P.H.a) (J.i P.H.L) := by
    rw [P.H.height,P.H.steps]; exact s.trees.ladders
  have recK : RowRecursion (J.i P.H.a) (J.i P.H.L) s.C K := by
    rw [P.H.height,P.H.steps]; exact rk
  have rows (i : (inner p).obj) (ia : (inner p).mem i P.H.a) (x : (inner p).obj)
      (hx : IU4102.row P.H.C i x) : IU4102.row s.C (J.i i) (J.i x) := by
    have tw' : IU4102.tower (J.i (inner p).omega) (J.i P.H.a) (J.i P.H.L) s.C s.E s.Q :=
      J.omega.symm ▸ tw
    have lad' : IU4102.ladder (J.i (inner p).omega) (J.i P.H.a) (J.i P.H.L) :=
      J.omega.symm ▸ lad
    exact (IU4101.towerAbsolute s.P.H (inner_zf p) J.initial P.H.tower tw' lad' oa (.inl ia)).1 x hx
  obtain ⟨F,rf⟩ := row_recursion (inner_zf p) P.H.ord P.H.tower P.H.ladder (inner_slots s P.H)
  have agree := J.row_recursion_read_abs (inner_zf p) s.P.H tw P.H.ord P.H.tower
    P.H.ladder (inner_slots s P.H) rf recK rows
  have ca := IU4103.subOfLe P.H.ord P.level P.c₀ P.below
  refine ⟨F,rf,fun y hy k => ?_⟩
  have yY : M.mem (J.i y) Y := (yr _).mpr (P.target ▸ rows P.c₀ ca y hy)
  have eq := agree P.c₀ ca y hy
  rw [P.target] at eq
  refine (P.read y hy k.v k.ok).symm.trans ((tests (J.number k) (J.i y)).trans ?_)
  rw [and_iff_right yY,eq,← J.view_abs,J.canonical_abs,J.fits_abs]
  rfl

theorem chart_tree :
    ∃ B, Tree (inner p).omega P.H.a P.H.L (addresses (inner p)) (inner p).omega B :=
  tree_exists (inner_zf p) P.H.ord P.H.ladder
    (fun i ia il n => (inner_slots s P.H i ia il n).symm) (addresses_spec (inner p)).1

theorem chart_side {B D G Atom R : (inner p).obj}
    (tr : Tree (inner p).omega P.H.a P.H.L (addresses (inner p)) (inner p).omega B)
    (fr : Frame D G)
    (ev : ∀ n, (inner p).mem n (inner p).omega → ∀ t, IU4102.val R n t ↔
      NorTruth D G P.edges Atom R n t) :
    ∃ X, Side (inner p).omega P.H.a P.H.L (addresses (inner p)) (inner p).omega B
      D G (observations D P.outputs R) X :=
  side_exists (inner_zf p) tr fr (observations_down (inner_zf p) P.outputs fr ev)

theorem read_output {d R F D G U V' x S y : (inner p).obj}
    (inside : ReductionIn s P (g := g) d R)
    (tests : ∀ y, IU4102.row P.H.C P.c₀ y → ∀ k : N (inner p),
      IU4102.row P.U k.v y ↔ Canonical k ∧ Fits (chartReal F P.c₀ y) k)
    (fil : DirectedFilter D G U)
    (run : IU4101.Eval (inner p).omega P.B P.edges P.labels x S)
    (hit : ∀ n, (inner p).mem n S ↔ (inner p).mem n (inner p).omega ∧
      ∃ q, (inner p).mem q U ∧ IU4102.val V' n q)
    (xy : IU4102.val d x y) (u b' : N (inner p)) :
    bit (chartReal F P.c₀ y) (locate u b') = 1 ↔
      ∃ t, (inner p).mem t U ∧ IU4102.rel (observations D P.outputs V') u.v b'.v t := by
  obtain ⟨J,jx,raw⟩ := inside.1.2.2.1 x y xy
  have eq := IU4101.evalAgreement (inner_zf p) P.me P.ml P.wf jx run (fun _ _ => Iff.rfl)
  subst J
  exact observe_realized (inner_zf p) fil hit (fun k =>
    (raw k.v k.ok).symm.trans (tests y (IU4103.typed inside.1.1 xy).2 k)) u b'

end IU4101CodedForce.Ground

