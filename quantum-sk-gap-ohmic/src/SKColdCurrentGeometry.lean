module
public import SKColdCurrentReach

@[expose] public section
noncomputable section
open scoped Classical
namespace SKCold.Current

/-- A quotient edge keeps the displacement, not only its unordered endpoints.
Thus antipodal orientations and multiple interaction ranges remain distinct. -/
structure Orbit (r : ℕ) where
  start : ZMod r
  displacement : ℕ

def project (r : ℕ) (x : ℤ) : ZMod r := x

def Orbit.finish {r : ℕ} (e : Orbit r) : ZMod r :=
  e.start + (e.displacement : ZMod r)

def Orbit.lineStart {r : ℕ} (e : Orbit r) (x : ℤ) : ℤ :=
  if project r x=e.start then x else x-(e.displacement : ℤ)

def Orbit.advance {r : ℕ} (e : Orbit r) (x : ℤ) : ℤ :=
  if project r x=e.start then x+(e.displacement : ℤ) else x-(e.displacement : ℤ)

theorem project_add (r : ℕ) (x : ℤ) (d : ℕ) :
    project r (x+(d:ℤ))=project r x+(d : ZMod r) := by
  simp [project]

theorem project_sub (r : ℕ) (x : ℤ) (d : ℕ) :
    project r (x-(d:ℤ))=project r x-(d : ZMod r) := by
  simp [project]

/-- The one actual lift of a tested nonloop quotient label out of a known
endpoint. It retains the displacement of this particular orbit. -/
theorem Orbit.lineStart_spec {r : ℕ} (e : Orbit r) (x : ℤ)
    (h : project r x=e.start ∨ project r x=e.finish) :
    project r (e.lineStart x)=e.start ∧
      project r (e.lineStart x+(e.displacement:ℤ))=e.finish ∧
      (x=e.lineStart x ∨ x=e.lineStart x+(e.displacement:ℤ)) := by
  by_cases h0 : project r x=e.start
  · simp [Orbit.lineStart,h0,project_add,Orbit.finish]
  · have h1 : project r x=e.finish := h.resolve_left h0
    have hx := project_sub r x e.displacement
    simp only [h1,Orbit.finish,add_sub_cancel_right] at hx
    have hy : x = (x-(e.displacement:ℤ))+(e.displacement:ℤ) := by omega
    simp only [Orbit.lineStart,if_neg h0]
    exact ⟨hx,by rw [project_add,hx];rfl,Or.inr hy⟩

theorem Orbit.lineStart_unique {r : ℕ} (e : Orbit r) (x u : ℤ)
    (hn : e.finish≠e.start)
    (hu : project r u=e.start) (hx : x=u ∨ x=u+(e.displacement:ℤ)) :
    u=e.lineStart x := by
  rcases hx with e0|e0
  · subst x
    simp [Orbit.lineStart,hu]
  · have he : project r x=e.finish := by rw [e0,project_add,hu];rfl
    rw [Orbit.lineStart,if_neg (he ▸ hn)]
    omega

theorem Orbit.advance_other_endpoint {r : ℕ} (e : Orbit r) (x : ℤ)
    (h : project r x=e.start ∨ project r x=e.finish) :
    (project r x=e.start ∧ project r (e.advance x)=e.finish) ∨
      (project r x=e.finish ∧ project r (e.advance x)=e.start) := by
  by_cases h0 : project r x=e.start
  · exact Or.inl ⟨h0, by rw [Orbit.advance,if_pos h0,project_add,h0];rfl⟩
  · have h1 := h.resolve_left h0
    exact Or.inr ⟨h1,by rw [Orbit.advance,if_neg h0,project_sub,h1,Orbit.finish,
      add_sub_cancel_right]⟩

theorem Orbit.advance_dist {r : ℕ} (e : Orbit r) (x : ℤ) :
    |e.advance x-x|=(e.displacement:ℤ) := by
  unfold Orbit.advance
  split
  · rw [add_sub_cancel_left,abs_of_nonneg (Int.natCast_nonneg _)]
  · have h : x-(e.displacement:ℤ)-x=-(e.displacement:ℤ) := by omega
    rw [h,abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]

def liftedEnd {r : ℕ} (x : ℤ) (es : List (Orbit r)) : ℤ :=
  es.foldl (fun v e => e.advance v) x

/-- Every chosen lift obtained in at most r tested steps of range D stays in
the actual integer interval of radius rD, with no cyclic metric upstairs. -/
theorem liftedEnd_dist {r D : ℕ} (x : ℤ) (es : List (Orbit r))
    (h : ∀ e ∈ es, e.displacement ≤ D) :
    |liftedEnd x es-x| ≤ (es.length:ℤ)*(D:ℤ) := by
  induction es generalizing x with
  | nil => simp [liftedEnd]
  | cons e es ih =>
    have hi := ih (e.advance x) (fun e he => h e (List.mem_cons_of_mem _ he))
    have hd : (e.displacement : ℤ) ≤ (D : ℤ) := by exact_mod_cast h e List.mem_cons_self
    rw [liftedEnd,List.foldl_cons]
    change |liftedEnd (e.advance x) es-x| ≤ ((e::es).length:ℤ)*(D:ℤ)
    calc
      _ = |(liftedEnd (e.advance x) es-e.advance x)+(e.advance x-x)| := by congr 1;ring
      _ ≤ |liftedEnd (e.advance x) es-e.advance x|+|e.advance x-x| := abs_add_le _ _
      _ ≤ (es.length:ℤ)*(D:ℤ)+(D:ℤ) := add_le_add hi (e.advance_dist x ▸ hd)
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring

end SKCold.Current
end

#print axioms SKCold.Current.Orbit.lineStart_spec
#print axioms SKCold.Current.Orbit.lineStart_unique
#print axioms SKCold.Current.Orbit.advance_other_endpoint
#print axioms SKCold.Current.liftedEnd_dist
