import IU222Budget
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I J F i H a A₀ : M.obj}

def diff (M : Model.{u}) (I F : M.obj) :=
  pick M.empty (Complement M I F)

theorem diff_spec (M : Model.{u}) (I F : M.obj) : Complement M I F (diff M I F) := by
  obtain ⟨b,h⟩ := complement M I F
  rw [diff,pick_spec h (fun _ e => M.ext _ _ fun z => (e z).trans (h z).symm)]
  exact h

def erase (M : Model.{u}) (F i : M.obj) := diff M F (single M i)

theorem erase_spec (M : Model.{u}) (F i z : M.obj) :
    M.mem z (erase M F i) ↔ M.mem z F ∧ z ≠ i := by
  rw [erase,diff_spec,single_mem]

theorem head_erase (h : Head M I F) (i : M.obj) : Head M I (erase M F i) :=
  ⟨fun z hz => h.1 z ((erase_spec _ _ _ _).mp hz).1,
    fin_sub h.2 (fun _ hz => ((erase_spec _ _ _ _).mp hz).1)⟩

theorem d_diff {u v : Γ → M.obj} (p : V A u) (q : V A v) :
    V A (fun t => diff M (u t) (v t)) := by
  apply V.pick (r:=fun t => Complement M (u t) (v t)) (V.const _)
  unfold Complement; fo

theorem d_head {u v : Γ → M.obj} (p : V A u) (q : V A v) :
    D A (fun t => Head M (u t) (v t)) := by unfold Head Sets.sub; fc

def FlipPair (M : Model.{u}) (I r t : M.obj) :=
  ∀ i, M.mem i I → TailEq (row M r i) (row M t i)

/-- Analytic statements still needed for this precise cover construction.
    The only family intersection here is for internally definable families. -/
structure FairFacts (M : Model.{u}) : Prop where
  sections : Sections M
  full : ∀ {I}, CountableIn M I → Positive M I (fun _ => True)
  simultaneous : ∀ {I J}, CountableIn M I → CountableIn M J →
    ∀ P : M.obj → M.obj → Prop, D (base M).up (fun t => P t.1 t.2) →
      (∀ j, M.mem j J → Typical M I (P j)) → Typical M I (fun r => ∀ j, M.mem j J → P j r)
  zero_one : ∀ {I}, CountableIn M I → ∀ P, D (base M) P →
    (∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → (P r ↔ P t)) →
    Typical M I P ∨ Null M I P

theorem realize (m : FairFacts M) (c : CountableIn M I) {P : M.obj → Prop}
    (h : Typical M I P) : ∃ r, Rows M I r ∧ P r := by
  apply byContradiction
  intro e
  exact m.full c (Null.subset h (fun r hr _ p => e ⟨r,hr,p⟩))

theorem all_heads (m : FairFacts M) (c : CountableIn M I)
    (P : M.obj → M.obj → Prop) (d : D (base M).up (fun t => P t.1 t.2))
    (h : ∀ F, Head M I F → Typical M I (P F)) :
    Typical M I (fun r => ∀ F, Head M I F → P F r) :=
  (m.simultaneous c (heads_countable c) P d
    (fun F hf => h F ((head_spec _ _ _).mp hf))).imp
    (fun _ _ z F hf => z F ((head_spec _ _ _).mpr hf))

def RealList (M : Model.{u}) (I A : M.obj) :=
  (∀ r, Rows M I r → ∃ g, Sequence M g ∧ ∀ z, M.mem z (read M A r) ↔
    ∃ j : N M, M.atPair g j.v z) ∧
  ∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → read M A r = read M A t

def OnList (M : Model.{u}) (I F A r y : M.obj) :=
  Typical M (diff M I F) (fun t => M.mem y (read M A (splice M I F r t)))

/-- Sole real-list inlet from §2.2.1. No meet or containment is assumed. -/
def Captured (M : Model.{u}) (I A : M.obj) :=
  Typical M I (fun r => ∀ y, M.mem y (read M A r) →
    ∃ F, Head M I F ∧ OnList M I F A r y)

def CaptureFor (M : Model.{u}) (I : M.obj) :=
  ∀ A, RealList M I A → Captured M I A

theorem capture_finite (f : FiniteIn M I) : CaptureFor M I := by
  intro A _
  apply typical_all
  intro r hr y hy
  refine ⟨I,⟨fun _ h => h,f⟩,typical_all ?_⟩
  intro t _
  have e : splice M I I r t = r := by
    apply rows_eq (spliced _ _ _ _ _) hr
    intro j hj
    rw [splice_at hj,ite_eq_left hj]
  rw [e]; exact hy

def RepresentsOutput (M : Model.{u}) (I a H A : M.obj) :=
  ∀ r, Rows M I r → read M A r = M.sUnion (Output M I a H r)

theorem real_list_graph (h : FiniteOutput M I H) (a : M.obj) :
    ∃ A, RepresentsOutput M I a H A ∧ RealList M I A := by
  let g := fun r => M.sUnion (Output M I a H r)
  have d : V (base M) g := by unfold g Output; fc
  have z : RepresentsOutput M I a H (array M (UniverseRows M I) g) :=
    fun _ hr => array_read (array_spec d) (rows_bound hr)
  refine ⟨_,z,?_,?_⟩
  · intro r hr
    rw [z r hr]
    exact output_roster h a r
  · intro r t hr ht e
    rw [z r hr,z t ht]
    exact roster_flip e a H

def Lives (M : Model.{u}) (I F a H r d : M.obj) :=
  Conditional M I F (diff M I F) a H (draw M F a r) d

theorem whole_class (h : FiniteOutput M I H) (l : RepresentsOutput M I a H A₀)
    {r : M.obj} (hr : Rows M I r) (y : Real M) :
    M.mem y.v (read M A₀ r) ↔ M.mem (degree y) (Output M I a H r) := by
  rw [l _ hr,Output,class_union (h _ (draw_degrees _ _ _ _)).2]
  exact ⟨fun ⟨z,e,hz⟩ => (Real.ext (r:=y) (s:=z) e).symm ▸ hz,fun t => ⟨_,rfl,t⟩⟩

theorem on_list_iff (h : FiniteOutput M I H) (l : RepresentsOutput M I a H A₀)
    (F r : M.obj) (y : Real M) :
    OnList M I F A₀ r y.v ↔ Lives M I F a H r (degree y) := by
  rw [Lives,conditional_iff]
  exact typical_congr (fun t _ => whole_class h l (spliced _ _ _ _ _) y)

theorem d_lives {i j a b r d : Γ → M.obj} (u : V A i) (v : V A j) (w : V A a)
    (l : V A b) (p : V A r) (e : V A d) :
    D A (fun t => Lives M (i t) (j t) (a t) (b t) (r t) (d t)) := by
  unfold Lives
  repeat' first | with_reducible apply d_diff | fs1

syntax "fl1" : tactic
macro_rules
 | `(tactic| fl1) => `(tactic| first
   | with_reducible apply d_diff | with_reducible apply d_head
   | with_reducible apply d_lives | fs1)
macro "fl222" : tactic => `(tactic| repeat' fl1)

theorem finite_capture (h : FiniteOutput M I H) (l : RepresentsOutput M I a H A₀)
    (z : Captured M I A₀) :
    Typical M I (fun r => ∀ d, M.mem d (Output M I a H r) →
      ∃ F, Head M I F ∧ Lives M I F a H r d) := by
  apply z.imp
  intro r hr u d hd
  obtain ⟨y,rfl⟩ := (h _ (draw_degrees M I a r)).2 d hd
  obtain ⟨F,hF,v⟩ := u y.v ((whole_class h l hr y).mpr hd)
  exact ⟨F,hF,(on_list_iff h l _ _ y).mp v⟩

theorem delete_all (m : FairFacts M) (s : FiniteSlices M) (c : CountableIn M I)
    (h : FiniteOutput M I H) (a : M.obj) :
    Typical M I (fun r => ∀ i, M.mem i I → ∀ d, M.mem d (Output M I a H r) →
      ¬ Cone M (X M a r i) d → Lives M I (erase M I i) a H r d) := by
  apply m.simultaneous c c
  · unfold erase Output single X row; fl222
  intro i hi
  have j : Complement M I (single M i) (erase M I i) := diff_spec _ _ _
  have e := M.ext _ _ (fun x => (diff_spec M I (erase M I i) x).trans ((omitted hi j x).symm))
  unfold Lives
  rw [e]
  exact delete_row s m.sections c hi j h a

end IU222FO
