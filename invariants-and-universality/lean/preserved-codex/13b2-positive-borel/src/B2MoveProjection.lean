import B2MovePlay
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

variable {I : V.obj → Prop}

def projectFrom (V : ZFCModel.{0}) (I : V.obj → Prop) (W x y : V.obj) :=
  sharpClassSat V.mem I (push x (push y (push (C V) (V.env W)))) readProjection

theorem projectFrom.iff (h : SharpActualInnerZF V I) (c : I (C V))
    {W : V.obj} (d : I W) (x y : V.obj) (mx : V.mem x (C V)) (my : V.mem y (C V)) :
    projectFrom V I W x y ↔ ∃ u, V.mem u (C V) ∧ ∀ v, V.mem v (C V) →
      V.atPair W (V.ordered x y) (V.ordered u v) := by
  let s := push x (push y (push (C V) (V.env W)))
  have a (n : Nat) : I (s n) := by
    rcases n with _|_|_|n
    · exact h.transitive _ _ c mx
    · exact h.transitive _ _ c my
    · exact c
    exact d
  unfold projectFrom readProjection
  rw [sharp_sat_exist_class]
  simp only [sharp_sat_and_class]
  constructor
  · rintro ⟨u,iu,m,t⟩
    refine ⟨u,m,?_⟩
    intro v n
    have iv := h.transitive _ _ c n
    exact (readMatrix.iff h _ (inner_push (inner_push a iu) iv)).mp (t v iv n)
  rintro ⟨u,m,p⟩
  have iu := h.transitive _ _ c m
  refine ⟨u,iu,m,?_⟩
  intro v iv n
  exact (readMatrix.iff h _ (inner_push (inner_push a iu) iv)).mpr (p v n)

theorem matrixOn.agrees {W : V.obj} (m : matrixOn V π B Q W)
    (h : SharpActualInnerZF V I) (c : I (C V)) (d : I W)
    (x y : V.obj) (mx : V.mem x (C V)) (my : V.mem y (C V)) :
    projectFrom V I W x y ↔ ∃ u, V.mem u (C V) ∧
      ∀ v, V.mem v (C V) → ∀ t, quartet V π x y u v t → V.mem t B := by
  rw [projectFrom.iff h c d x y mx my]
  apply exists_congr
  intro u
  exact and_congr_right fun mu => forall_congr' fun v =>
    forall_congr' fun mv => m.2 x y u v mx my mu mv

end IU13B2.Dyadic.InternalTree.Loom
