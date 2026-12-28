import WeftConstraints
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}

theorem lit_uniform (a l k t i : Nat) : Uniform (fun M s =>
    Lit M (s a) (s l) (s k) (s t) (s i)) := by
  unfold Lit Settled Downward Dark
  packetFO

theorem description_uniform (a l k i u : Nat) :
    Uniform (fun M s => s u = description M (s a) (s l) (s k) (s i)) := by
  apply SyntaxAll.change (P₀ := fun M s => ∃ y z, y = M.ordered (s a) (s l) ∧
    z = M.ordered (s k) (s i) ∧ s u = M.ordered y z)
  · packetFO
  intro M s
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem fit_uniform (d t o : Nat) :
    Uniform (fun M s => M.sub (s t) (s o) ∧ ∀ u, M.mem u (s d) → testPoint M u (s t)) := by
  unfold testPoint
  repeat first | apply description_uniform | apply lit_uniform | apply subF | apply memF | apply con | apply exF | apply allF | apply toF

def FitNames (M : Presentation O) (D τ d o : V.obj) :=
  Checked V M.carrier D d ∧ Checked V M.carrier V.omega o ∧
  ∃ φ : Formula, ∀ {G : Set V.obj}, ∀ g : Generic O G,
    fits (extension M g) ((checkInclusion M g).j D) (g.name τ) ↔
      Seen G (Forces O (Arg V d τ o) φ)

theorem fit_names (M : Presentation O) (D τ : V.obj) : ∃ d o, FitNames M D τ d o := by
  obtain ⟨d,h⟩ := labels_total V M.carrier D
  obtain ⟨o,k⟩ := labels_total V M.carrier V.omega
  obtain ⟨φ,w⟩ := fit_uniform 0 1 2
  refine ⟨d,o,h,k,φ,?_⟩
  intro G g
  let E := extension M g
  let j := checkInclusion M g
  have x : j.j D = g.name d := check_eq M g h
  have y : E.omega = g.name o := (j.natural.symm.trans (check_eq M g k))
  refine Iff.trans ?_ (g.truth _ _)
  apply Iff.trans _ (w E (g.name ∘ Arg V d τ o)).symm
  change fits E (j.j D) (g.name τ) ↔ E.sub (g.name τ) (g.name o) ∧
    ∀ u, E.mem u (g.name d) → testPoint E u (g.name τ)
  unfold fits
  rw [←x,←y]
  exact and_congr (E.laws.power_spec _ _) Iff.rfl

end IU13B2.Dyadic.InternalTree.Loom
