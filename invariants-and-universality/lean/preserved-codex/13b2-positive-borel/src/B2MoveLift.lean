import B2MoveFrame
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

theorem sharp_lift_one_way (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (tc : ∀ n, sharpLiteralConstructible V B (t n))
    (same : ∀ p, V.mem p M.carrier →
      sharpSame V B (sharpForceFrame M p s) (sharpForceFrame M p t))
    (c : Nat → Bool) (φ : Formula) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
        (fun i => evaluateSlot M g (s i) (c i)) φ →
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
        (fun i => evaluateSlot M g (t i) (c i)) φ := by
  obtain ⟨w,h⟩ := validLift.exists c pc sc
  have eq : (fun i => evaluateSlot M g (s i) (c i)) = g.name ∘ w :=
    funext fun i => ((h i).2.val g).symm
  erw [eq,sharp_marked_actual_ordinary_truth M g pc lc φ w (fun i => (h i).1)]
  rintro ⟨p,b,d⟩
  obtain ⟨v,k,a⟩ := h.force pc lc (g.valid p b) sc tc
    (same p ((M.valid _).mpr (g.valid p b))) d
  have eq' : (fun i => evaluateSlot M g (t i) (c i)) = g.name ∘ v :=
    funext fun i => ((k i).2.val g).symm
  erw [eq',sharp_marked_actual_ordinary_truth M g pc lc φ v (fun i => (k i).1)]
  exact ⟨_,b,a⟩

theorem sharp_lift_names_and_checks (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (tc : ∀ n, sharpLiteralConstructible V B (t n))
    (same : ∀ p, V.mem p M.carrier →
      sharpSame V B (sharpForceFrame M p s) (sharpForceFrame M p t))
    (c : Nat → Bool) (φ : Formula) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
        (fun i => evaluateSlot M g (s i) (c i)) φ ↔
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
        (fun i => evaluateSlot M g (t i) (c i)) φ :=
  ⟨sharp_lift_one_way M g pc lc sc tc same c φ,
    sharp_lift_one_way M g pc lc tc sc (fun _ i => (same _ i).rev) c φ⟩

end IU13B2.Dyadic.InternalTree.Loom
