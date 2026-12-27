import SISeed

/-! Identity separation at depth one supplies the old-span hypothesis
at depth two for every label function, including noninjective labels. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Rule

theorem apart_of_pair_ne (e : Tolerances) (w v : Word Bits 1) (j k : Row e 1)
    (hne : (w,j) ≠ (v,k)) :
    Replacement.Apart (angle e 1).q 16 (1/2)
      (name e true 1 w j) (name e true 1 v k) := by
  apply apart_of_seed_ne
  intro he
  obtain ⟨hw,hj⟩ := (seed_eq_iff e w v j k).mp he
  exact hne (Prod.ext hw hj)

theorem pair_ne_of_label_ne {X Y A : Type} (g : X → Y → A)
    (x x' : X) (y y' : Y) (h : g x y ≠ g x' y') : (x,y) ≠ (x',y') := by
  intro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact h rfl

theorem oldApart_any_label {A : Type} (e : Tolerances) (g : Word Bits 1 → Row e 1 → A)
    (w v : Word Bits 2) (j k : Row e 2) :
    Replacement.OldApart e 1 g w v j k 16 (1/8) := by
  intro i i' hne
  have hd : (prev w, old e 1 w j i) ≠ (prev v, old e 1 v k i') :=
    pair_ne_of_label_ne g (prev w) (prev v) (old e 1 w j i) (old e 1 v k i') hne
  have h := apart_of_pair_ne e (prev w) (prev v) (old e 1 w j i) (old e 1 v k i') hd
  intro o T p U hx hy hT hU
  exact (by norm_num : (1/8 : ℝ) ≤ 1/2).trans (h o T p U hx hy hT hU)

end ToralAbC.Symbolic.DepthOne
