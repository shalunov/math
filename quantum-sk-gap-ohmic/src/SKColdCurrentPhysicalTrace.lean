module
public import SKColdCurrentClosedMesh

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E V : Type}

theorem logged_member_pending {src dst : E → V} {score : TraceState E V → E → ℕ}
    (fuel : ℕ) (s : TraceState E V) {q : TestLog E V}
    (hq : q ∈ (logged src dst score fuel s).2) :
    q.2.1 ∈ pending src dst q.1.base := by
  induction fuel generalizing s with
  | zero => exact False.elim (List.not_mem_nil hq)
  | succ fuel ih =>
    rw [logged] at hq
    split at hq
    · next h =>
      rcases List.mem_cons.mp hq with rfl|hh
      · exact h.choose_spec
      · exact ih _ hh
    · exact False.elim (List.not_mem_nil hq)

theorem logged_input_routes {src dst : E → V} {root : V} {score : TraceState E V → E → ℕ}
    (fuel : ℕ) {s : TraceState E V} (hs : liveRoutes src dst root s) {q : TestLog E V}
    (hq : q ∈ (logged src dst score fuel s).2) :
    liveRoutes src dst root q.1 := by
  induction fuel generalizing s with
  | zero => exact False.elim (List.not_mem_nil hq)
  | succ fuel ih =>
    rw [logged] at hq
    split at hq
    · next h =>
      rcases List.mem_cons.mp hq with rfl|hh
      · exact hs
      · exact ih (commit_route (Finset.mem_filter.mp h.choose_spec).2 hs _) hh
    · exact False.elim (List.not_mem_nil hq)

theorem logged_input_untouched {src dst : E → V} {score : TraceState E V → E → ℕ}
    (fuel : ℕ) (s : TraceState E V) {q : TestLog E V}
    (hq : q ∈ (logged src dst score fuel s).2) : q.2.1∈s.base.untouched := by
  induction fuel generalizing s with
  | zero => exact False.elim (List.not_mem_nil hq)
  | succ fuel ih =>
    rw [logged] at hq
    split at hq
    · next h =>
      rcases List.mem_cons.mp hq with rfl|hh
      · exact pending_untouched h.choose_spec
      · exact Finset.mem_of_mem_erase (ih _ hh)
    · exact False.elim (List.not_mem_nil hq)

theorem logged_labels_nodup (src dst : E → V) (score : TraceState E V → E → ℕ)
    (fuel : ℕ) (s : TraceState E V) :
    ((logged src dst score fuel s).2.map (fun q => q.2.1)).Nodup := by
  induction fuel generalizing s with
  | zero => exact List.nodup_nil
  | succ fuel ih =>
    rw [logged]
    split
    · next h =>
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih _⟩
      intro hm
      obtain ⟨q,hq,hval⟩ := List.mem_map.mp hm
      have ht := logged_input_untouched fuel _ hq
      change q.2.1 ∈ (s.base.untouched.erase h.choose) at ht
      exact (Finset.ne_of_mem_erase ht) hval
    · exact List.nodup_nil

variable {r : ℕ}

theorem LabelWalk.project_phys {orbit : E → Orbit r}
    (hloop : ∀ e, (orbit e).finish ≠ (orbit e).start)
    {es : List E} {a b : ZMod r} (walk : LabelWalk (Orbit.start ∘ orbit)
      (Orbit.finish ∘ orbit) a es b) {x : ℤ} (hx : project r x=a) :
    project r (liftedEnd x (es.map orbit))=b := by
  induction walk with
  | nil => exact hx
  | @snoc es u v e walk he ih =>
    rw [List.map_append,liftedEnd,List.foldl_append]
    change project r ((orbit e).advance (liftedEnd x (es.map orbit)))=v
    rcases he with h|h
    · simp only [Function.comp_apply] at h
      rw [Orbit.advance, if_pos (ih.trans h.1.symm), project_add,ih,←h.1]
      exact h.2
    · simp only [Function.comp_apply] at h
      have hq : project r (liftedEnd x (es.map orbit)) ≠ (orbit e).start :=
        fun hh => hloop e (h.1.trans (ih.symm.trans hh))
      rw [Orbit.advance, if_neg hq,project_sub,ih,←h.1,Orbit.finish,add_sub_cancel_right]
      exact h.2

/-- Physical upstairs current key of this actual logged test, reached by
lifting its stored route from integer zero. The displacement stays labeled. -/
def physicalKey (orbit : E → Orbit r) (q : TestLog E (ZMod r)) : ℤ × ℕ :=
  let e := orbit q.2.1
  let u := sourceEnd (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) q.1 q.2.1
  let x := liftedEnd 0 ((q.1.route u).map orbit)
  (e.lineStart x,e.displacement)

theorem logged_physical_key {orbit : E → Orbit r}
    (hloop : ∀ e, (orbit e).finish ≠ (orbit e).start)
    {score : TraceState E (ZMod r) → E → ℕ}
    (fuel : ℕ) {s : TraceState E (ZMod r)}
    (hs : liveRoutes (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) 0 s)
    {q : TestLog E (ZMod r)}
    (hq : q∈(logged (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) score fuel s).2) :
    project r (physicalKey orbit q).1=(orbit q.2.1).start ∧
    project r ((physicalKey orbit q).1+((physicalKey orbit q).2:ℤ))=
      (orbit q.2.1).finish := by
  have hP := logged_member_pending fuel s hq
  obtain ⟨hs0,_,hd⟩ := cut_orientation (Finset.mem_filter.mp hP).2
  have hw := logged_input_routes fuel hs hq _ hs0
  have hl := hw.project_phys hloop (x := 0) (by simp [project])
  have he : project r (liftedEnd 0 ((q.1.route
      (sourceEnd (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) q.1 q.2.1)).map orbit))=
      (orbit q.2.1).start ∨ project r (liftedEnd 0 ((q.1.route
      (sourceEnd (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) q.1 q.2.1)).map orbit))=
      (orbit q.2.1).finish := by
    rcases hd with h|h
    · exact Or.inl (hl.trans h.1.symm)
    · exact Or.inr (hl.trans h.1.symm)
  have hspec := (orbit q.2.1).lineStart_spec _ he
  exact ⟨hspec.1,hspec.2.1⟩

/-- Distinct quotient orbit labels cannot collide on an upstairs tested edge.
This rules out duplicate physical line-copy toggles from parallel quotient
edge orbits; the displacement and initial residue recover the orbit. -/
theorem physical_key_recovers_label {orbit : E → Orbit r} (hO : Function.Injective orbit)
    {q q' : TestLog E (ZMod r)}
    (hq : project r (physicalKey orbit q).1=(orbit q.2.1).start)
    (hq' : project r (physicalKey orbit q').1=(orbit q'.2.1).start)
    (h : physicalKey orbit q=physicalKey orbit q') : q.2.1=q'.2.1 := by
  have h1 := hq.symm.trans ((congrArg (fun p : ℤ×ℕ => project r p.1) h).trans hq')
  have h2 : (orbit q.2.1).displacement=(orbit q'.2.1).displacement := congrArg Prod.snd h
  apply hO
  cases e : orbit q.2.1
  cases e' : orbit q'.2.1
  simp_all

end SKCold.Current
end

#print axioms SKCold.Current.logged_labels_nodup
#print axioms SKCold.Current.LabelWalk.project_phys
#print axioms SKCold.Current.logged_physical_key
#print axioms SKCold.Current.physical_key_recovers_label
