import SharpMarkedAddressIn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par : V.obj}

def sharpDownward (V : ZFCModel.{0}) (A E D : V.obj) : Prop :=
  V.sub D A ∧ ∀ x, V.mem x D → ∀ y, V.mem y A → V.atPair E y x → V.mem y D

def sharpBSub (a b : Nat) : SharpBoundedFormula := .allMem a (.mem 0 (b+1))

def sharpBDown (A E D : Nat) : SharpBoundedFormula :=
  (sharpBSub D A).and
    (.allMem D (.allMem (A+1) (.imp (sharpBAtPair (E+2) 0 1) (.mem 0 (D+2)))))

theorem sharp_bdown_sat (s : Nat → V.obj) (A E D : Nat) :
    (sharpBDown A E D).sat V s ↔ sharpDownward V (s A) (s E) (s D) := by
  unfold sharpBDown sharpBSub sharpDownward Sets.sub
  simp only [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat,sharp_bat_pair_sat,push]

def sharpMarkedHull (V : ZFCModel.{0}) (Par A E i D : V.obj) : Prop :=
  sharpLiteralConstructible V Par D ∧ sharpDownward V A E D ∧ V.mem i D ∧
    ∀ U, sharpLiteralConstructible V Par U → sharpDownward V A E U → V.mem i U → V.sub D U

def sharpHullTest : Formula :=
  .all (.imp (sharpBDown 2 3 0).compile (.imp (.mem 4 0) (.mem 1 0)))

def sharpHullFormula : Formula :=
  sharpOrdAnd (sharpBDown 2 3 0).compile (sharpOrdAnd (.mem 1 0)
    (.all (.imp (sharpBDown 3 4 0).compile (.imp (.mem 2 0) (sharpBSub 1 0).compile))))

theorem sharp_hull_test_truth {x A E i : V.obj}
    (xc : sharpLiteralConstructible V Par x) (ac : sharpLiteralConstructible V Par A)
    (ec : sharpLiteralConstructible V Par E) (ic : sharpLiteralConstructible V Par i) :
    sharpClassSat V.mem (sharpLiteralConstructible V Par) (push x (push A (push E (V.env i)))) sharpHullTest ↔
      ∀ U, sharpLiteralConstructible V Par U → sharpDownward V A E U → V.mem i U → V.mem x U := by
  let C := sharpLiteralConstructible V Par
  let w := push x (push A (push E (V.env i)))
  have wc (n : Nat) : C (w n) := by
    cases n with
    | zero => exact xc
    | succ n => cases n with
      | zero => exact ac
      | succ n => cases n with | zero => exact ec | succ n => exact ic
  have eq (U : V.obj) (uc : C U) :
      sharpClassSat V.mem C (push U w) (sharpBDown 2 3 0).compile ↔ sharpDownward V A E U :=
    ((sharpBDown 2 3 0).absolute C (sharp_literal_constructible_transitive V Par) _
      (fun n => by cases n with | zero => exact uc | succ n => exact wc n)).trans (sharp_bdown_sat _ _ _ _)
  change (∀ U, C U → sharpClassSat V.mem C (push U w) (sharpBDown 2 3 0).compile →
      V.mem i U → V.mem x U) ↔ _
  exact ⟨fun h U uc ud hub => h U uc ((eq U uc).mpr ud) hub,fun h U uc ud hub => h U uc ((eq U uc).mp ud) hub⟩

theorem sharp_hull_formula_truth {D A E i : V.obj}
    (dc : sharpLiteralConstructible V Par D) (ac : sharpLiteralConstructible V Par A)
    (ec : sharpLiteralConstructible V Par E) (ic : sharpLiteralConstructible V Par i) :
    sharpClassSat V.mem (sharpLiteralConstructible V Par) (push D (push i (push A (V.env E)))) sharpHullFormula ↔
      sharpMarkedHull V Par A E i D := by
  classical
  let C := sharpLiteralConstructible V Par
  let w := push D (push i (push A (V.env E)))
  have wc (n : Nat) : C (w n) := by
    cases n with
    | zero => exact dc
    | succ n => cases n with
      | zero => exact ic
      | succ n => cases n with | zero => exact ac | succ n => exact ec
  have tr := sharp_literal_constructible_transitive V Par
  have own : sharpClassSat V.mem C w (sharpBDown 2 3 0).compile ↔ sharpDownward V A E D :=
    ((sharpBDown 2 3 0).absolute C tr _ wc).trans (sharp_bdown_sat _ _ _ _)
  have next (U : V.obj) (uc : C U) (n : Nat) : C (push U w n) := by
    cases n with | zero => exact uc | succ n => exact wc n
  have down (U : V.obj) (uc : C U) :
      sharpClassSat V.mem C (push U w) (sharpBDown 3 4 0).compile ↔ sharpDownward V A E U :=
    ((sharpBDown 3 4 0).absolute C tr _ (next U uc)).trans (sharp_bdown_sat _ _ _ _)
  have sub (U : V.obj) (uc : C U) :
      sharpClassSat V.mem C (push U w) (sharpBSub 1 0).compile ↔ V.sub D U :=
    (sharpBSub 1 0).absolute C tr _ (next U uc)
  change sharpClassSat V.mem C w sharpHullFormula ↔ _
  unfold sharpHullFormula sharpOrdAnd sharpMarkedHull
  simp only [sharpClassSat,imp_false,not_imp,not_not]
  change (sharpClassSat V.mem C w (sharpBDown 2 3 0).compile ∧ V.mem i D ∧
    ∀ U, C U → sharpClassSat V.mem C (push U w) (sharpBDown 3 4 0).compile →
      V.mem i U → sharpClassSat V.mem C (push U w) (sharpBSub 1 0).compile) ↔ _
  rw [own]
  constructor
  · rintro ⟨d,id,m⟩
    exact ⟨dc,d,id,fun U uc ud iu => (sub U uc).mp (m _ uc ((down U uc).mpr ud) iu)⟩
  · rintro ⟨_,d,id,m⟩
    exact ⟨d,id,fun U uc ud iu => (sub U uc).mpr (m _ uc ((down U uc).mp ud) iu)⟩

theorem sharp_marked_hull_exists {A E i : V.obj} (ac : sharpLiteralConstructible V Par A)
    (ec : sharpLiteralConstructible V Par E) (ia : V.mem i A) :
    ∃ D, sharpMarkedHull V Par A E i D := by
  let w := push A (push E (V.env i))
  have tr := sharp_literal_constructible_transitive V Par
  have ic := tr _ _ ac ia
  have wc (n : Nat) : sharpLiteralConstructible V Par (w n) := by
    cases n with
    | zero => exact ac
    | succ n => cases n with | zero => exact ec | succ n => exact ic
  obtain ⟨D,dc,rd⟩ := sharp_marked_separation V Par A ac sharpHullTest w (fun i _ => wc i)
  let C := sharpLiteralConstructible V Par
  have rd' (x : V.obj) :
      V.mem x D ↔ V.mem x A ∧ ∀ U, C U → sharpDownward V A E U → V.mem i U → V.mem x U :=
    (rd x).trans (and_congr_right fun xa => sharp_hull_test_truth (tr _ _ ac xa) ac ec ic)
  refine ⟨D,dc,⟨fun _ h => ((rd' _).mp h).1,?_⟩,(rd' _).mpr ⟨ia,fun _ _ _ h => h⟩,?_⟩
  · intro x xd y ya yx
    exact (rd' _).mpr ⟨ya,fun U uc ud iu => ud.2 _ (((rd' _).mp xd).2 _ uc ud iu) _ ya yx⟩
  · exact fun U uc ud iu x xd => ((rd' _).mp xd).2 _ uc ud iu

theorem sharp_marked_hull_unique {A E i D F : V.obj}
    (g : sharpMarkedHull V Par A E i D) (h : sharpMarkedHull V Par A E i F) : D = F :=
  V.laws.ext _ _ fun x => ⟨g.2.2.2 _ h.1 h.2.1 h.2.2.1 x,h.2.2.2 _ g.1 g.2.1 g.2.2.1 x⟩

theorem sharp_marked_predecessor_set {A E i : V.obj}
    (ac : sharpLiteralConstructible V Par A) (ec : sharpLiteralConstructible V Par E) (ia : V.mem i A) :
    ∃ P, sharpLiteralConstructible V Par P ∧ ∀ j, V.mem j P ↔ V.mem j A ∧ V.atPair E j i := by
  let w := push E (V.env i)
  have tr := sharp_literal_constructible_transitive V Par
  have ic := tr _ _ ac ia
  have wc (k : Nat) : sharpLiteralConstructible V Par (w k) := by
    cases k with | zero => exact ec | succ k => exact ic
  obtain ⟨P,pc,rp⟩ := sharp_marked_separation V Par A ac (sharpBAtPair 1 0 2).compile w (fun i _ => wc i)
  refine ⟨P,pc,fun j => (rp j).trans (and_congr_right fun ja => ?_)⟩
  exact ((sharpBAtPair 1 0 2).absolute _ tr _ (fun k => by
    cases k with | zero => exact tr _ _ ac ja | succ k => exact wc k)).trans (sharp_bat_pair_sat _ _ _ _)

theorem sharp_marked_hull_decompose {A E i D : V.obj}
    (ac : sharpLiteralConstructible V Par A) (ec : sharpLiteralConstructible V Par E)
    (d : sharpMarkedHull V Par A E i D) :
    ∀ x, V.mem x D ↔ x = i ∨ ∃ j H, V.mem j A ∧ V.atPair E j i ∧
      sharpMarkedHull V Par A E j H ∧ V.mem x H := by
  let C := sharpLiteralConstructible V Par
  have ia := d.2.1.1 _ d.2.2.1
  have tr := sharp_literal_constructible_transitive V Par
  have ic := tr _ _ ac ia
  obtain ⟨P,pc,rp⟩ := sharp_marked_predecessor_set ac ec ia
  let w := push A (V.env E)
  have wc (k : Nat) : C (w k) := by cases k with | zero => exact ac | succ k => exact ec
  have proof (j : V.obj) (jp : V.mem j P) :
      ∃ H, C H ∧ sharpClassSat V.mem C (push H (push j w)) sharpHullFormula ∧
        ∀ G, C G → sharpClassSat V.mem C (push G (push j w)) sharpHullFormula → G = H := by
    have ja := ((rp j).mp jp).1
    have jc := tr _ _ ac ja
    obtain ⟨H,h⟩ := sharp_marked_hull_exists ac ec ja
    exact ⟨H,h.1,(sharp_hull_formula_truth h.1 ac ec jc).mpr h,fun G gc gg =>
      sharp_marked_hull_unique ((sharp_hull_formula_truth gc ac ec jc).mp gg) h⟩
  obtain ⟨Y,yc,ry⟩ := sharp_marked_replacement V Par P pc sharpHullFormula w (fun i _ => wc i) proof
  let Q := V.sUnion Y
  have qc := sharp_marked_union yc
  have q (x : V.obj) : V.mem x Q ↔ ∃ j H, V.mem j A ∧ V.atPair E j i ∧
      sharpMarkedHull V Par A E j H ∧ V.mem x H := by
    refine (V.laws.union_spec _ _).trans ?_
    constructor
    · rintro ⟨H,hy,xH⟩
      obtain ⟨hc,j,jp,h⟩ := (ry _).mp hy
      obtain ⟨ja,ji⟩ := (rp _).mp jp
      exact ⟨j,H,ja,ji,(sharp_hull_formula_truth hc ac ec (tr _ _ ac ja)).mp h,xH⟩
    · rintro ⟨j,H,ja,ji,hh,xH⟩
      exact ⟨H,(ry _).mpr ⟨hh.1,j,(rp _).mpr ⟨ja,ji⟩,
        (sharp_hull_formula_truth hh.1 ac ec (tr _ _ ac ja)).mpr hh⟩,xH⟩
  let U := V.sUnion (V.pair Q (V.singleton i))
  have uc := sharp_marked_insert qc ic
  have cut (x : V.obj) : V.mem x U ↔ x = i ∨ V.mem x Q := by
    refine (V.laws.union_spec _ _).trans ?_
    constructor
    · rintro ⟨Z,zu,xz⟩
      rcases (V.laws.pair_spec _ _ _).mp zu with rfl|rfl
      · exact .inr xz
      · exact .inl (((V.laws.pair_spec _ _ _).mp xz).elim id id)
    · rintro (rfl|xQ)
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),xQ⟩
  have ud : sharpDownward V A E U := by
    constructor
    · intro x xu
      rcases (cut _).mp xu with rfl|xq
      · exact ia
      · obtain ⟨_,_,_,_,h,xh⟩ := (q _).mp xq
        exact h.2.1.1 _ xh
    · intro x xu y ya yx
      apply (cut _).mpr
      apply Or.inr
      apply (q _).mpr
      rcases (cut _).mp xu with rfl|xq
      · obtain ⟨H,h⟩ := sharp_marked_hull_exists ac ec ya
        exact ⟨y,H,ya,yx,h,h.2.2.1⟩
      · obtain ⟨j,H,ja,ji,hh,xh⟩ := (q _).mp xq
        exact ⟨j,H,ja,ji,hh,hh.2.1.2 _ xh _ ya yx⟩
  have du := d.2.2.2 U uc ud ((cut _).mpr (.inl rfl))
  intro x
  refine ⟨fun xd => ((cut _).mp (du _ xd)).imp id (q _).mp,?_⟩
  rintro (rfl|⟨j,H,ja,ji,hh,xh⟩)
  · exact d.2.2.1
  · have jd := d.2.1.2 _ d.2.2.1 _ ja ji
    exact hh.2.2.2 D d.1 d.2.1 jd _ xh

end IU13B2.Dyadic.InternalTree.Loom
