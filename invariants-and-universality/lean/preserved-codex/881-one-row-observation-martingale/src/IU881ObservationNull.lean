import IU881Oscillation

/-! Internal Borel coding and countable null unions for the oscillation
events. Quantification over all input words is internal as well. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500
variable {G B μ : M.obj} {p : Real M} {P Q : Real M → Prop} {F : N M → Real M → Prop}
         {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x : Γ → Real M} {f g : Γ → M.obj}

theorem neg_event (d : Region M P) :
    tapeSet M (fun x => ¬ P x) = ClopenDiff M (IU882.C M) (tapeSet M P) := by
  apply M.ext
  intro t
  rw [tapeSet_mem (P:=fun x => ¬ P x) (fun v => (d v).neg),clopenDiff_spec,tapeSet_mem d]
  exact and_congr_right fun a => by rw [and_iff_right a]

theorem borel_all (d : tapeSequence M F) (b : ∀ i, M.mem (tapeSet M (F i)) (ActualBorel M)) :
    M.mem (tapeSet M (fun x => ∀ i, F i x)) (ActualBorel M) := by
  have c : tapeSequence M (fun i x => ¬ F i x) := fun a v => (d a v).neg
  have h := roster_borel c (fun i => by
    rw [neg_event (P:=F i) (fun v => d (Num.const _) v)]
    exact (actualBorel_sigma M).2.2.1 _ (b i))
  have t : (fun x => ∀ i, F i x) = (fun x => ¬ ∃ i, ¬ F i x) :=
    funext fun _ => propext (not_exists_not.symm)
  rw [t,neg_event (P:=fun x => ∃ i, ¬ F i x) (tape_ex (F:=fun i x => ¬ F i x) c)]
  exact (actualBorel_sigma M).2.2.1 _ h

theorem borel_and (d : Region M P) (c : Region M Q)
    (b : M.mem (tapeSet M P) (ActualBorel M)) (a : M.mem (tapeSet M Q) (ActualBorel M)) :
    M.mem (tapeSet M (fun x => P x ∧ Q x)) (ActualBorel M) := by
  have r : tapeSet M (fun x => P x ∧ Q x) = TapeMeet M (tapeSet M P) (tapeSet M Q) := by
    apply M.ext
    intro t
    rw [tapeSet_mem (P:=fun x => P x ∧ Q x) (fun v => (d v).and (c v)),
      tapeMeet_spec,tapeSet_mem d,tapeSet_mem c]
    exact ⟨fun ⟨h,u,v⟩ => ⟨⟨h,u⟩,h,v⟩,fun ⟨⟨h,u⟩,_,v⟩ => ⟨h,u,v⟩⟩
  rw [r]
  exact borel_meet b a

def zeroEvent (M : Model.{u}) (μ : M.obj) (P : Real M → Prop) :=
  M.mem (tapeSet M P) (ActualBorel M) ∧ read M μ (tapeSet M P) = M.empty

theorem null_ex (m : NativeFair M μ) (d : tapeSequence M F) (s : ∀ i, zeroEvent M μ (F i)) :
    zeroEvent M μ (fun x => ∃ i, F i x) := by
  obtain ⟨f,b,t⟩ := tape_roster d (fun i => (s i).1)
  refine ⟨roster_borel d (fun i => (s i).1),?_⟩
  let H := tapeRoster M F
  have g := disjointize_borel f
  have y := disjointize_disjoint (G:=H) (fun i => ((actualBorel_spec _).mp (f.2 _ i.ok)).1)
  rw [t,← disjointize_union,m.1.2.2.2 _ g y]
  apply countableCutSum_empty (probability_values_maps m.1 g)
  intro i
  rw [values_read]
  have sub : M.sub (read M (Disjointize M H) i.v) (tapeSet M (F i)) := by
    rw [disjointize_read,← b i]
    exact fun _ z => ((clopenDiff_spec _ _ _).mp z).1
  have a := probability_mono m.1 (g.2 _ i.ok) (s i).1 sub
  rw [(s i).2] at a
  exact M.ext _ _ fun j => ⟨a j,fun z => (M.empty_spec j z).elim⟩

def readsTest (M : Model.{u}) (G B μ : M.obj) (a : N M) (q : QPos M) (high : Bool) (w : N M) :=
  if high then cutHas (prediction M G B μ a w) q else ¬ cutHas (prediction M G B μ a w) q

theorem readsTestD (G B μ : M.obj) (u : Num A i) (v : V A f) (high : Bool) (w : Num A j) :
    D A (fun t => readsTest M G B μ (i t) (qRead M (f t)) high (j t)) := by
  have z := ((numQReadNum v).cp (numQReadDen v)).v.mem (predictionV G B μ u w)
  cases high
  · exact z.neg
  · exact z

theorem visitsD (G B μ : M.obj) (u : Num A i) (v : V A f) (high : Bool) (z : RV A x) :
    D A (fun t => visits M G B μ (i t) (qRead M (f t)) high (x t)) := by
  apply D.allN
  apply D.exN
  have n := (Num.norm (V.last A)).up
  have l := Num.norm (V.last A.up)
  exact (n.le l).and (readsTestD G B μ u.up.up v.up.up high (cylD (observationV G B z).up.up l))

theorem visit_borel (e : obstructs p G B) (μ : M.obj) (a : N M) (y : M.obj) (high : Bool) :
    M.mem (tapeSet M (visits M G B μ a (qRead M y) high)) (ActualBorel M) := by
  let T := readsTest M G B μ a (qRead M y) high
  let F := fun (n : N M) (x : Real M) => ∃ k, n ≤ k ∧ T (Cyl (observation M G B x) k)
  have d : tapeSequence M F := by
    intro Γ A i x n v
    apply D.exN
    have k := Num.norm (V.last A)
    exact (n.up.le k).and (readsTestD G B μ (Num.const a) (V.const y) high (cylD (observationV G B v).up k))
  apply borel_all d
  intro n
  let test := fun w => n ≤ lo w ∧ T w
  have b : LocalPred M test := fun v => ((Num.const n).le v.lo).and
    (readsTestD G B μ (Num.const a) (V.const y) high v)
  have h : tapeSet M (F n) = hitSet M G B test := by
    apply M.ext
    intro t
    rw [tapeSet_mem (P:=F n) (fun v => d (Num.const _) v),hit_spec e b]
    apply and_congr_right
    intro _
    exact exists_congr fun k => by simp only [test,Cyl,lo_tab]
  rw [h]
  exact hit_borel e b

def crossing (M : Model.{u}) (G B μ : M.obj) (a i j : N M) :=
  oscillates M G B μ a (qRead M i.v) (qRead M j.v)

theorem crossingD (G B μ : M.obj) (u : Num A i) (v : Num A j) (w : Num A k) (z : RV A x) :
    D A (fun t => crossing M G B μ (i t) (j t) (k t) (x t)) :=
  (dObjQLt v.v w.v).and ((visitsD G B μ u v.v false z).and (visitsD G B μ u w.v true z))

theorem crossing_zero (m : NativeFair M μ) (e : obstructs p G B) (a i j : N M) :
    zeroEvent M μ (crossing M G B μ a i j) := by
  have d : Region M (crossing M G B μ a i j) :=
    fun z => crossingD G B μ (Num.const _) (Num.const _) (Num.const _) z
  have b : M.mem (tapeSet M (crossing M G B μ a i j)) (ActualBorel M) := by
    by_cases h : QLt (qRead M i.v) (qRead M j.v)
    · have k : crossing M G B μ a i j =
          (fun x => visits M G B μ a (qRead M i.v) false x ∧ visits M G B μ a (qRead M j.v) true x) :=
        funext fun _ => propext (and_iff_right h)
      rw [k]
      exact borel_and (fun z => visitsD _ _ _ (Num.const _) (V.const _) _ z)
        (fun z => visitsD _ _ _ (Num.const _) (V.const _) _ z)
        (visit_borel e μ a i.v false) (visit_borel e μ a j.v true)
    have k : tapeSet M (crossing M G B μ a i j) = M.empty := M.ext _ _ fun t =>
      ⟨fun z => (h ((tapeSet_mem d _).mp z).2.1).elim,fun z => (M.empty_spec t z).elim⟩
    rw [k]
    exact borel_empty _
  exact ⟨b,oscillation_null (a:=a) (q:=qRead M i.v) (r:=qRead M j.v) m e b
    (fun t z => ((tapeSet_mem d t).mp z).2)⟩

def unstable (M : Model.{u}) (G B μ : M.obj) (x : Real M) :=
  ∃ a i j, crossing M G B μ a i j x

theorem unstableD (M : Model.{u}) (G B μ : M.obj) : Region M (unstable M G B μ) := by
  intro Γ A x z
  apply D.exN; apply D.exN; apply D.exN
  exact crossingD G B μ (Num.norm (V.last A)).up.up (Num.norm (V.last A.up)).up
    (Num.norm (V.last A.up.up)) z.up.up.up

theorem unstable_zero (m : NativeFair M μ) (e : obstructs p G B) :
    zeroEvent M μ (unstable M G B μ) := by
  apply null_ex (F:=fun a x => ∃ i j, crossing M G B μ a i j x) m
  · intro Γ A i x v z
    apply D.exN; apply D.exN
    exact crossingD G B μ v.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)) z.up.up
  intro a
  apply null_ex (F:=fun i x => ∃ j, crossing M G B μ a i j x) m
  · intro Γ A i x v z
    apply D.exN
    exact crossingD G B μ (Num.const _) v.up (Num.norm (V.last A)) z.up
  intro i
  exact null_ex (F:=crossing M G B μ a i) m
    (fun w z => crossingD G B μ (Num.const _) (Num.const _) w z) (crossing_zero m e a i)

end IU881.Freeze
