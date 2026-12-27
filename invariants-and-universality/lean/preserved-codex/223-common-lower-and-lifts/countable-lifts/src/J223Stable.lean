import RN223Scope
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

def Same (M : Model.{u}) (F r t : M.obj) :=
  ∀ i, M.mem i F → row M r i = row M t i

theorem Same.rev (h : Same M F r t) : Same M F t r := fun i hi => (h i hi).symm
theorem Same.chain (h : Same M F r t) (g : Same M F t z) : Same M F r z :=
  fun i hi => (h i hi).trans (g i hi)
theorem Same.sub (h : Same M F r t) (s : M.sub G F) : Same M G r t :=
  fun i hi => h i (s i hi)

theorem filled (s : M.sub F I) (r t : M.obj) : Same M F (splice M I F r t) r := by
  intro i hi
  rw [splice_at (s i hi),ite_eq_left hi]

theorem splice_eq (h : Same M F r t) (I z : M.obj) :
    splice M I F r z = splice M I F t z := by
  apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
  intro i hi
  rw [splice_at hi,splice_at hi]
  split
  next p => exact h _ p
  next => rfl

def Stable (M : Model.{u}) (I F a Y r : M.obj) :=
  Exact M I F a r (Output M I a Y r) ∧
  Typical M (diff M I F) (fun t => Output M I a Y (splice M I F r t) = Output M I a Y r)

theorem stable (sec : Sections M) (c : CountableIn M I)
    (y : OneOutput M I Y) (s : Reads M I F a Y) : Typical M I (Stable M I F a Y) := by
  apply typical_pair (read_exact s)
  apply (section_iff sec c s.1.1 (diff_spec M I F) (by unfold Output; cp223)).mpr
  apply (fixed_on sec c y s (fun _ h => h) s.1.1 (diff_spec M I F)).imp
  rintro b _ ⟨d,_,h⟩
  apply h.imp
  intro t _ e
  apply h.imp
  intro q _ u
  rw [splice_eq (filled s.1.1 b t),e,u]

theorem stable_eq (c : CountableIn M I) (h : Stable M I F a Y r)
    (v : Stable M I F a Y t) (s : Same M F r t) :
    Output M I a Y r = Output M I a Y t := by
  obtain ⟨x,_,l,k⟩ := witness (tail_count c F) (typical_pair h.2 v.2)
  rw [splice_eq s] at l
  exact l.symm.trans k

theorem pos_exists {P : M.obj → Prop} (h : Positive M I P) :
    ∃ r, Rows M I r ∧ P r := by
  apply byContradiction
  intro e
  exact (pos_iff.mp h) (typical_all fun r hr p => e ⟨r,hr,p⟩)

theorem pos_inter {P Q : M.obj → Prop} (h : Positive M I P) (q : Typical M I Q) :
    Positive M I (fun r => P r ∧ Q r) := by
  intro e
  have t : Typical M I (fun r => ¬ (P r ∧ Q r)) :=
    e.subset fun _ _ v => byContradiction v
  exact (pos_iff.mp h) ((typical_pair t q).imp fun _ _ u p => u.1 ⟨p,u.2⟩)

/-- Almost every member of P lies on a positive continuation section.
The continuation is sampled using an entire independent copy. -/
theorem next_pos (sec : Sections M) (s : M.sub F M.omega) (P : M.obj → Prop)
    (e : D (base M) (fun r => P r →
      Positive M M.omega (fun t => P (splice M M.omega F r t))))
    (g : ∀ r, D (base M) (fun t => ¬ P (splice M M.omega F r t))) :
    Typical M M.omega (fun r => P r →
      Positive M M.omega (fun t => P (splice M M.omega F r t))) := by
  have c := countable_omega M
  have p := diff_spec M M.omega F
  apply (section_iff sec c s p e).mpr
  apply typical_all
  intro r _
  by_cases h : Positive M M.omega (fun t => P (splice M M.omega F r t))
  · apply typical_all
    intro t _ _
    simp only [splice_eq (filled s r t)]
    exact h
  have u : Typical M M.omega (fun t => ¬ P (splice M M.omega F r t)) :=
    byContradiction (fun u => h (pos_iff.mpr u))
  have sub : M.sub (diff M M.omega F) M.omega := fun _ a => ((p _).mp a).1
  have a := (section_iff sec c sub (swap_part s p) (g r)).mp u
  apply a.imp
  intro t _ q m
  obtain ⟨y,_,k⟩ := witness (countable_sub c s) q
  have eq : splice M M.omega F r (splice M M.omega (diff M M.omega F) t y) =
      splice M M.omega F r t := by
    apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
    intro i hi
    rw [splice_at hi,splice_at hi]
    split
    next => rfl
    next b => rw [splice_at hi,ite_eq_left ((p _).mpr ⟨hi,b⟩)]
  exact (k (eq.symm ▸ m)).elim

end IU223FO.Path
