import SharpMarkedCollapseEquation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par : V.obj}

def sharpMarkedLocalCollapse (V : ZFCModel.{0}) (Par A E i F : V.obj) : Prop :=
  sharpLiteralConstructible V Par F ∧ ∃ H U, sharpMarkedHull V Par A E i H ∧
    sharpLiteralConstructible V Par U ∧ sharpCollapseEquation V H E F U

def sharpCollapseExists (p : Formula) : Formula := .imp (.all (.imp p .bot)) .bot

theorem sharp_collapse_exists_truth (V : ZFCModel.{0}) (C : V.obj → Prop)
    (s : Nat → V.obj) (p : Formula) :
    sharpClassSat V.mem C s (sharpCollapseExists p) ↔ ∃ x, C x ∧ sharpClassSat V.mem C (push x s) p := by
  classical
  unfold sharpCollapseExists
  change (¬∀ x, C x → ¬ sharpClassSat V.mem C (push x s) p) ↔ _
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun x hx hi => n ⟨x,hx,hi⟩)),
    fun ⟨x,hx,hp⟩ n => n x hx hp⟩

def sharpLocalHullRename : Nat → Nat := push 1 (push 3 (push 4 (fun _ => 5)))

def sharpLocalCollapseFormula : Formula :=
  sharpCollapseExists (sharpCollapseExists (sharpOrdAnd (sharpRename sharpLocalHullRename sharpHullFormula)
    (sharpBCollapseEquation 1 5 2 0).compile))

theorem sharp_local_collapse_formula_truth {A E i F : V.obj} (ac : sharpLiteralConstructible V Par A)
    (ec : sharpLiteralConstructible V Par E) (ic : sharpLiteralConstructible V Par i)
    (fc : sharpLiteralConstructible V Par F) :
    sharpClassSat V.mem (sharpLiteralConstructible V Par) (push F (push i (push A (V.env E))))
      sharpLocalCollapseFormula ↔ sharpMarkedLocalCollapse V Par A E i F := by
  classical
  let C := sharpLiteralConstructible V Par
  let w := push F (push i (push A (V.env E)))
  have wc (k : Nat) : C (w k) := by
    cases k with | zero => exact fc | succ k => cases k with
      | zero => exact ic | succ k => cases k with | zero => exact ac | succ k => exact ec
  have tr := sharp_literal_constructible_transitive V Par
  have eq (H U : V.obj) :
      (push U (push H w)) ∘ sharpLocalHullRename = push H (push i (push A (V.env E))) := by
    funext n
    cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n => cases n <;> rfl
  have hull (H U : V.obj) (hc : C H) :
      sharpClassSat V.mem C (push U (push H w)) (sharpRename sharpLocalHullRename sharpHullFormula) ↔
        sharpMarkedHull V Par A E i H := by
    rw [sharp_class_rename,eq]
    exact sharp_hull_formula_truth hc ac ec ic
  have col (H U : V.obj) (hc : C H) (uc : C U) :
      sharpClassSat V.mem C (push U (push H w)) (sharpBCollapseEquation 1 5 2 0).compile ↔
      sharpCollapseEquation V H E F U :=
    ((sharpBCollapseEquation 1 5 2 0).absolute C tr _ (fun k => by
      cases k with | zero => exact uc | succ k => cases k with | zero => exact hc | succ k => exact wc k)).trans
      (sharp_bcollapse_equation_sat _ _ _ _ _)
  change sharpClassSat V.mem C w sharpLocalCollapseFormula ↔ _
  unfold sharpLocalCollapseFormula
  rw [sharp_collapse_exists_truth]
  constructor
  · rintro ⟨H,hc,h⟩
    obtain ⟨U,uc,j⟩ := (sharp_collapse_exists_truth V C _ _).mp h
    have j' : sharpClassSat V.mem C (push U (push H w)) (sharpRename sharpLocalHullRename sharpHullFormula) ∧
        sharpClassSat V.mem C (push U (push H w)) (sharpBCollapseEquation 1 5 2 0).compile := by
      simpa only [sharpOrdAnd,sharpClassSat,imp_false,not_imp,not_not] using j
    exact ⟨fc,H,U,(hull _ _ hc).mp j'.1,uc,(col _ _ hc uc).mp j'.2⟩
  · rintro ⟨_,H,U,hh,uc,col'⟩
    refine ⟨H,hh.1,(sharp_collapse_exists_truth V C _ _).mpr ⟨U,uc,?_⟩⟩
    have p := (hull H U hh.1).mpr hh
    have q := (col H U hh.1 uc).mpr col'
    simpa only [sharpOrdAnd,sharpClassSat,imp_false,not_imp,not_not] using And.intro p q

theorem sharp_local_collapse_from_restriction {A E i G T H F : V.obj}
    (gm : V.Map G A T) (onto : V.Onto G A T) (trans : V.isTrans T)
    (edges : sharpRosterEdges V A E G)
    (h : sharpMarkedHull V Par A E i H) (fm : V.Map F H T)
    (ag : sharpAssignmentAgree V H G F) (fc : sharpLiteralConstructible V Par F) :
    sharpMarkedLocalCollapse V Par A E i F := by
  obtain ⟨F',col,agree⟩ := sharp_restrict_actual_roster gm onto trans edges h.2.1
  have eq : F = F' := V.laws.ext _ _ fun z => by
    constructor
    · intro hz
      obtain ⟨i,ih,rfl⟩ := fm.1 _ hz
      exact (agree _ _ ih).mp ((ag _ _ ih).mpr (fm.2 _ ih).2)
    · intro hz
      obtain ⟨i,ih,rfl⟩ := col.1.1 _ hz
      exact (ag _ _ ih).mp ((agree _ _ ih).mpr (col.1.2 _ ih).2)
  subst F'
  exact ⟨fc,H,V.sUnion (V.sUnion F),h,sharp_marked_union (sharp_marked_union fc),
    sharp_collapse_range_change col⟩

theorem sharp_local_collapse_unique {A E G T i F F' : V.obj} (gm : V.Map G A T)
    (onto : V.Onto G A T) (trans : V.isTrans T) (edges : sharpRosterEdges V A E G)
    (h : sharpMarkedLocalCollapse V Par A E i F) (k : sharpMarkedLocalCollapse V Par A E i F') :
    F = F' := by
  obtain ⟨_,H,U,hH,_,hF⟩ := h
  obtain ⟨_,J,W,hJ,_,hF'⟩ := k
  have eq := sharp_marked_hull_unique hH hJ
  subst J
  have l := sharp_collapse_roster_unique gm onto trans edges hH.2.1 hF
  have r := sharp_collapse_roster_unique gm onto trans edges hH.2.1 hF'
  apply V.laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨j,jh,rfl⟩ := hF.1.1 _ hz
    exact (r _ _ jh).mp ((l _ _ jh).mpr (hF.1.2 _ jh).2)
  · intro hz
    obtain ⟨j,jh,rfl⟩ := hF'.1.1 _ hz
    exact (l _ _ jh).mp ((r _ _ jh).mpr (hF'.1.2 _ jh).2)

theorem sharp_marked_collect_local_collapses {A E G T P : V.obj}
    (ac : sharpLiteralConstructible V Par A) (ec : sharpLiteralConstructible V Par E)
    (gm : V.Map G A T) (onto : V.Onto G A T) (trans : V.isTrans T)
    (edges : sharpRosterEdges V A E G)
    (pc : sharpLiteralConstructible V Par P) (pa : V.sub P A)
    (full : ∀ i, V.mem i P → ∃ F, sharpMarkedLocalCollapse V Par A E i F) :
    ∃ Y, sharpLiteralConstructible V Par Y ∧
      ∀ F, V.mem F Y ↔ ∃ i, V.mem i P ∧ sharpMarkedLocalCollapse V Par A E i F := by
  let w := push A (V.env E)
  have wc (i : Nat) : sharpLiteralConstructible V Par (w i) := by
    cases i with | zero => exact ac | succ i => exact ec
  have rf (i : V.obj) (ip : V.mem i P) :
      ∃ F, sharpLiteralConstructible V Par F ∧
        sharpClassSat V.mem (sharpLiteralConstructible V Par) (push F (push i w)) sharpLocalCollapseFormula ∧
        ∀ H, sharpLiteralConstructible V Par H →
          sharpClassSat V.mem (sharpLiteralConstructible V Par) (push H (push i w)) sharpLocalCollapseFormula →
          H = F := by
    obtain ⟨F,h⟩ := full i ip
    have ic := sharp_literal_constructible_transitive V Par _ _ ac (pa _ ip)
    exact ⟨F,h.1,(sharp_local_collapse_formula_truth ac ec ic h.1).mpr h,fun H hc hH =>
      sharp_local_collapse_unique gm onto trans edges ((sharp_local_collapse_formula_truth ac ec ic hc).mp hH) h⟩
  obtain ⟨Y,yc,ry⟩ := sharp_marked_replacement V Par P pc sharpLocalCollapseFormula w (fun i _ => wc i) rf
  refine ⟨Y,yc,fun F => (ry F).trans ?_⟩
  exact ⟨fun ⟨fc,i,ip,h⟩ => ⟨i,ip,(sharp_local_collapse_formula_truth ac ec
      (sharp_literal_constructible_transitive V Par _ _ ac (pa _ ip)) fc).mp h⟩,
    fun ⟨i,ip,h⟩ => ⟨h.1,i,ip,(sharp_local_collapse_formula_truth ac ec
      (sharp_literal_constructible_transitive V Par _ _ ac (pa _ ip)) h.1).mpr h⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
