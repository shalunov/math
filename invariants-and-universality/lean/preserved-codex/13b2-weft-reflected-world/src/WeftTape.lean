import WeftPrefixReading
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

theorem tape_congr (m : V.Map b V.omega A) (z : Narrow V X Y T S) (a : Ranked V S)
    (w : OutputTest V π X Y T S π₀ d r U H v n K g)
    (x : V.mem t (C V)) (y : V.mem u (C V)) (l : TapeOf V π b s t) (k : TapeOf V π b s u) :
    (V.mem t K ↔ V.mem u K) ∧ V.app g t = V.app g u := by
  obtain ⟨_,B,f,o,e⟩ := w
  have c := o.2 t x
  have c' := o.2 u y
  have eq : V.app f t = V.app f u := by
    have q : Computed V V.omega V.empty V.one π X Y T S t V.omega (V.app f u) := by
      refine ⟨c'.1,c'.2.1,?_⟩
      intro i i₀
      refine (c'.2.2 _ i₀).trans (and_congr_right fun _ =>
        forall_congr' fun j => imp_congr_right fun j₀ => imp_congr_right fun _ =>
          exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ =>
            and_congr_right fun _ => forall_congr' fun n => imp_congr_right fun n₀ => iff_congr Iff.rfl ?_)
      exact (k _ _ _ (m.2 _ j₀).2 n₀).trans (l _ _ _ (m.2 _ j₀).2 n₀).symm
    apply V.laws.ext
    intro i
    by_cases u₀ : V.mem i V.omega
    · exact consistent z a c q u₀ u₀
    exact iff_of_false (fun p => u₀ (c.1 _ p)) (fun p => u₀ (q.1 _ p))
  constructor
  · rw [(e _ x).1,(e _ y).1,eq]
  apply V.laws.ext
  intro i
  by_cases i₀ : V.mem i V.omega
  · rw [(e _ x).2 _ i₀,(e _ y).2 _ i₀,eq]
  exact iff_of_false (fun a => i₀ ((V.laws.power_spec _ _).mp (B.1.2 _ x).1 _ a))
    (fun a => i₀ ((V.laws.power_spec _ _).mp (B.1.2 _ y).1 _ a))

end IU13B2.Dyadic.InternalTree.Loom
