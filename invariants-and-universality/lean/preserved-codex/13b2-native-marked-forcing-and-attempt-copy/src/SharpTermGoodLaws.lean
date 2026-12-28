import SharpTermChainValidator
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

private def sharpExists (p : Formula) : Formula := Formula.imp (Formula.all (Formula.imp p Formula.bot)) Formula.bot

private theorem sharp_class_exists {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (p : Formula) :
    sharpClassSat r C s (sharpExists p) ↔ ∃ x, C x ∧ sharpClassSat r C (push x s) p := by
  classical
  unfold sharpExists
  simp only [sharpClassSat]
  constructor
  · intro h
    by_contra no
    exact h (fun x hx hi => no ⟨x,hx,hi⟩)
  · rintro ⟨x,hx,hi⟩ h
    exact h x hx hi

/-- Formula-relative elementary initial segments contain each uniquely
defined actual Skolem witness on admissible parameters. Hence an ordinal
term value lands strictly below the next indiscernible height. -/
theorem sharp_term_below_next_indiscernible {V : ZFCModel.{0}} {C T : V.obj → Prop}
    (s : Nat → V.obj) (p : Formula) (a next : V.obj)
    (sub : ∀ x, T x → C x)
    (reflect : sharpClassSat V.mem C s (sharpExists p) ↔
      sharpClassSat V.mem T s (sharpExists p))
    (up : ∀ x, T x → sharpClassSat V.mem T (push x s) p → sharpClassSat V.mem C (push x s) p)
    (height : ∀ x, T x → V.Ordinal x → V.mem x next)
    (ha : C a) (pA : sharpClassSat V.mem C (push a s) p)
    (ord : V.Ordinal a)
    (uniq : ∀ x, C x → sharpClassSat V.mem C (push x s) p → x = a) :
    V.mem a next := by
  obtain ⟨x,hx,tx⟩ := (sharp_class_exists _ _ _ _).mp
    (reflect.mp ((sharp_class_exists _ _ _ _).mpr ⟨_,ha,pA⟩))
  have e := uniq x (sub x hx) (up x hx tx)
  subst x
  exact height a hx ord

/-- Remarkability at an actual named lower ordinal: once indiscernible
reselection preserves all formulas with that witness fixed, uniqueness
identifies the reseated ordinal term's actual value. -/
theorem sharp_remarkable_term_value {V : ZFCModel.{0}} {C : V.obj → Prop}
    (p : Formula) (s t : Nat → V.obj) (a b lower : V.obj)
    (preserved : ∀ q : Formula,
      sharpClassSat V.mem C (push a s) q ↔ sharpClassSat V.mem C (push a t) q)
    (ha : C a) (below : V.mem a lower)
    (left : sharpClassSat V.mem C (push a s) p)
    (unique : ∀ x, C x → sharpClassSat V.mem C (push x t) p → x = b) :
    a = b ∧ V.mem b lower := by
  have eq := unique _ ha ((preserved p).mp left)
  exact ⟨eq,eq ▸ below⟩

end IU13B2.Dyadic.InternalTree.Loom
