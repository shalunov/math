module
public import SKColdCurrentPhysicalTrace

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SKCold.Current

variable {E V : Type}

def shortRoutes (s : TraceState E V) : Prop :=
  ∀ v∈s.base.reached,(s.route v).length+1≤s.base.reached.card

theorem commit_positive_reached {src dst : E → V} {s : TraceState E V} {e : E}
    (h : crosses s.base.reached (src e) (dst e)) {q : ℕ} (hq : q≠0) :
    (commit src dst s e q).base.reached=insert (newEnd src dst s e) s.base.reached := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · simp only [commit,test,if_neg hq,newEnd,if_pos h1]
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)]
  · simp only [commit,test,if_neg hq,newEnd,if_neg h2]
    rw [Finset.insert_eq_of_mem h1]

theorem commit_short {src dst : E → V} {s : TraceState E V} {e : E}
    (h : crosses s.base.reached (src e) (dst e)) (hs : shortRoutes s) (q : ℕ) :
    shortRoutes (commit src dst s e q) := by
  intro v hv
  by_cases hq : q=0
  · simpa [commit,test,hq] using hs v (by simpa [commit,test,hq] using hv)
  · obtain ⟨ha,hb,_⟩ := cut_orientation h
    rw [commit_positive_reached h hq] at hv ⊢
    rw [Finset.card_insert_of_notMem hb]
    by_cases hv' : v=newEnd src dst s e
    · have hm := hs _ ha
      simp only [commit,if_neg hq,if_pos hv',List.length_append,List.length_singleton]
      omega
    · have hm := hs v ((Finset.mem_insert.mp hv).resolve_left hv')
      simp only [commit,if_neg hq,if_neg hv']
      omega

theorem logged_input_short {src dst : E → V} {score : TraceState E V → E → ℕ}
    (fuel : ℕ) {s : TraceState E V} (hs : shortRoutes s) {q : TestLog E V}
    (hq : q∈(logged src dst score fuel s).2) : shortRoutes q.1 := by
  induction fuel generalizing s with
  | zero => exact False.elim (List.not_mem_nil hq)
  | succ fuel ih =>
    rw [logged] at hq
    split at hq
    · next h =>
      rcases List.mem_cons.mp hq with rfl|hh
      · exact hs
      · exact ih (commit_short (Finset.mem_filter.mp h.choose_spec).2 hs _) hh
    · exact False.elim (List.not_mem_nil hq)

theorem Orbit.lineStart_displacement {r : ℕ} (e : Orbit r) (x : ℤ) :
    |e.lineStart x-x|≤(e.displacement:ℤ) ∧
      |e.lineStart x+(e.displacement:ℤ)-x|≤(e.displacement:ℤ) := by
  unfold Orbit.lineStart
  by_cases h : project r x=e.start
  · rw [if_pos h,sub_self,abs_zero,add_sub_cancel_left,abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨Int.natCast_nonneg _,le_rfl⟩
  · rw [if_neg h,show x-(e.displacement:ℤ)-x=-(e.displacement:ℤ) by omega,
      abs_neg,abs_of_nonneg (Int.natCast_nonneg _),
      show x-(e.displacement:ℤ)+(e.displacement:ℤ)-x=0 by omega,abs_zero]
    exact ⟨le_rfl,Int.natCast_nonneg _⟩

/-- Both endpoints of every actual logged physical line edge lie inside the
specified finite line interval of radius rD when started at one root. -/
theorem physical_key_window [Fintype E] {r : ℕ} [NeZero r] {orbit : E → Orbit r} {D : ℕ}
    (hD : ∀ e, (orbit e).displacement≤D)
    {score : TraceState E (ZMod r) → E → ℕ} (fuel : ℕ) (a : ZMod r)
    {q : TestLog E (ZMod r)}
    (hq : q∈(logged (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) score fuel
      ⟨⟨{a},univ⟩,fun _ => []⟩).2) :
    |(physicalKey orbit q).1|≤(r:ℤ)*(D:ℤ) ∧
      |(physicalKey orbit q).1+((physicalKey orbit q).2:ℤ)|≤(r:ℤ)*(D:ℤ) := by
  have hi : shortRoutes (⟨⟨{a},univ⟩,fun _ => []⟩ : TraceState E (ZMod r)) := by
    intro v hv
    simp
  have hh := logged_input_short fuel hi hq
  have hP := logged_member_pending fuel _ hq
  obtain ⟨ha,_,_⟩ := cut_orientation (Finset.mem_filter.mp hP).2
  let u := sourceEnd (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) q.1 q.2.1
  let es := (q.1.route u).map orbit
  let x := liftedEnd 0 es
  have hc : es.length+1≤r := by
    rw [List.length_map]
    exact (hh _ ha).trans (by simpa using (Finset.card_le_univ (s := q.1.base.reached)))
  have hD0 : ∀ e∈es,e.displacement≤D := by
    intro e he
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
    exact hD f
  obtain ⟨hls,hlf⟩ := (orbit q.2.1).lineStart_displacement x
  have hd : ((orbit q.2.1).displacement:ℤ)≤(D:ℤ) := by exact_mod_cast hD q.2.1
  have hx : |x|≤(es.length:ℤ)*(D:ℤ) := by
    simpa [x] using liftedEnd_dist 0 es hD0
  have hl : (es.length:ℤ)+1≤(r:ℤ) := by exact_mod_cast hc
  have hbound (p : ℤ) (hp : |p-x|≤(D:ℤ)) : |p|≤(r:ℤ)*(D:ℤ) := by
    calc
      |p| = |(p-x)+x| := by rw [sub_add_cancel]
      _ ≤ |p-x|+|x| := abs_add_le _ _
      _ ≤ (D:ℤ) + (es.length:ℤ)*(D:ℤ) := add_le_add hp hx
      _ = ((es.length:ℤ)+1)*(D:ℤ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg _)
  exact ⟨hbound _ (hls.trans hd),hbound _ (hlf.trans hd)⟩

end SKCold.Current
end

#print axioms SKCold.Current.commit_short
#print axioms SKCold.Current.physical_key_window
