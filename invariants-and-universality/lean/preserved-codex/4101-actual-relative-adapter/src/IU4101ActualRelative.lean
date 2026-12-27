import Relative824
import IU222ActualRelativeBind
import IU4101DictionaryInitial

/-! §4.10.1. The shared-omega inclusion for the existing parameter model.
The characteristic graph of a native real is a real parameter. It is
not assumed to satisfy the extra well-foundedness in Brief824.code. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

open IU823FO IU4101ADRecoding IU4101DictionaryInitial
open IU222FO.SharedNatGraph IU222FO.GraphRealFacade IU222FO.ActualRelative
noncomputable section
namespace IU4101ActualRelative
universe u
variable {I M : Model.{u}}
local instance modelMem (O : Model.{u}) : Membership O.obj O.obj := membership O

theorem initial (e : Embed I M) :
    @IU4101.Initial M.obj (membership M) I.obj (membership I) e.inc := by
  refine ⟨fun _ _ h => e.injective h, ?_⟩
  intro a x
  change M.mem x (e.inc a) ↔ ∃ b, I.mem b a ∧ e.inc b = x
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := e.downward a x h
    exact ⟨b,(e.mem_iff b a).mp h,rfl⟩
  · rintro ⟨b,h,rfl⟩
    exact (e.mem_iff b a).mpr h

def inclusion (p : Real M) : Inclusion (inner p) M :=
  ⟨(IU222FO.ActualRelative.compare p).inc,
    initial (IU222FO.ActualRelative.compare p), (IU222FO.ActualRelative.compare p).omega⟩

/-- Infinity in the given relative model, expressed in the tower language. -/
theorem innerOmega (p : Real M) :
    @IU4102.omega (inner p).obj (membership (inner p)) (inner p).omega := by
  let N := inner p
  have h := (original p).inside
  have succ (x : N.obj) : @IU4102.succ N.obj (membership N) x (N.succ x) :=
    fun y => (h.succ_iff x y).trans or_comm
  refine ⟨⟨⟨N.empty,N.infinity.1.1,N.empty_spec⟩,
    fun x hx => ⟨N.succ x,N.infinity.1.2 x hx,succ x⟩⟩,?_⟩
  intro A ind
  apply N.infinity.2
  obtain ⟨⟨z,hz,empty⟩,step⟩ := ind
  constructor
  · have eq := N.ext z N.empty fun y =>
      ⟨fun v => (empty y v).elim,fun v => (N.empty_spec y v).elim⟩
    exact eq ▸ hz
  · intro x hx
    obtain ⟨y,hy,sy⟩ := step x hx
    have eq := N.ext y (N.succ x) fun t => (sy t).trans (succ x t).symm
    exact eq ▸ hy

/-- Keep both the original graph and its actual subset-real interpretation. -/
theorem parameter (p : Real M) :
    Brief824.Relative.pureZFC (inner p).toSets ∧
      (inclusion p).i (inner p).omega = M.omega ∧
      (inclusion p).i (innerGraph p) = characteristicGraph p ∧
      (inclusion p).real (innerReal p) = p :=
  ⟨(actual_inner_zfc p).1,(inclusion p).omega,compare_graph p,compare_parameter p⟩

/-- The same numbers and finite words, including nonstandard lengths. -/
theorem reads (p : Real M) (n : N (inner p)) :
    (inclusion p).number n = (IU222FO.ActualRelative.compare p).nat n ∧
    (inclusion p).i (IU823FO.read (inner p) (innerGraph p) n.v) =
      IU823FO.read M (characteristicGraph p) ((inclusion p).number n).v ∧
    (inclusion p).number (IU823FO.val (inner p) (innerGraph p) n) =
      IU823FO.val M (characteristicGraph p) ((inclusion p).number n) ∧
    (IU4101Cantor.Fits p ((inclusion p).number n) ↔ IU4101Cantor.Fits (innerReal p) n) := by
  have graph := (parameter p).2.2.1
  have real := (parameter p).2.2.2
  refine ⟨rfl,?_,?_,?_⟩
  · exact ((inclusion p).object_read _ _).trans
      (congrArg (fun g => IU823FO.read M g ((inclusion p).number n).v) graph)
  · exact ((inclusion p).number_read _ _).trans
      (congrArg (fun g => IU823FO.val M g ((inclusion p).number n)) graph)
  · have f := (inclusion p).fits_abs (innerReal p) n
    rw [real] at f
    exact f

/-- Membership in one supplied inner circuit matrix, on all outer
indices. An outer matrix must be identified with this specific image. -/
theorem matrix (p : Real M) (A : (inner p).obj) (B : M.obj)
    (m : @IU4101.Matrix (inner p).obj (membership (inner p)) (inner p).omega A)
    (image : (inclusion p).i A = B) :
    @IU4101.Matrix M.obj (membership M) M.omega B ∧
    ∀ j k : N M, @IU4102.val M.obj (membership M) B j.v k.v ↔
      ∃ x y : N (inner p), (inclusion p).number x = j ∧ (inclusion p).number y = k ∧
        @IU4102.val (inner p).obj (membership (inner p)) A x.v y.v := by
  subst B
  let J := inclusion p
  refine ⟨J.omega ▸ J.initial.matrixUp m,?_⟩
  intro j k
  constructor
  · obtain ⟨x,rfl⟩ := J.number_surj j
    obtain ⟨y,rfl⟩ := J.number_surj k
    exact fun h => ⟨x,y,rfl,rfl,(J.initial.valAbs A x.v y.v).mp h⟩
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact J.initial.valUp h

end IU4101ActualRelative
