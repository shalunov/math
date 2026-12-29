import G53Parity
import G53Boundary

/-!
Finite records for sections on active subtrees. The ambient portrait
space is infinite, but a finite set of signals generates only finitely
many sums since every coordinate has exponent two.
-/

noncomputable section
namespace G53

theorem image_records {A B C : Type*} {S : Set A} (f : A → B) (key : A → C)
    (fin : (key '' S).Finite)
    (small : ∀ g ∈ S, ∃ T : Set B, T.Finite ∧ ∀ h ∈ S, key h = key g → f h ∈ T) :
    (f '' S).Finite := by
  let bag (k : C) := f '' {h | h ∈ S ∧ key h = k}
  have hf : ∀ k ∈ key '' S, (bag k).Finite := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨T,ft,good⟩ := small g hg
    apply ft.subset
    rintro _ ⟨h,⟨hh,e⟩,rfl⟩
    exact good h hh e
  apply (fin.biUnion hf).subset
  rintro _ ⟨g,hg,rfl⟩
  exact Set.mem_biUnion ⟨g,hg,rfl⟩ ⟨g,⟨hg,rfl⟩,rfl⟩

abbrev Profile := Node → ZMod 2 × ZMod 2

theorem profile_double (u : Profile) : u + u = 0 := by
  have d (x : ZMod 2) : x+x = 0 := by
    rw [← two_mul,show (2 : ZMod 2) = 0 from by decide,zero_mul]
  funext w
  exact Prod.ext (d (u w).1) (d (u w).2)

theorem stable_finite (S : Set Profile) (fin : S.Finite) :
    ∃ T : Set Profile, T.Finite ∧ 0 ∈ T ∧ ∀ f ∈ S, ∀ g ∈ T, f + g ∈ T := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨{0},Set.finite_singleton _,rfl,fun f h => h.elim⟩
  | @insert x S _ _ ih =>
    obtain ⟨T,ft,z,ok⟩ := ih
    refine ⟨T ∪ (x + ·) '' T,ft.union (ft.image _),Or.inl z,?_⟩
    intro f hf g hg
    rcases Set.mem_insert_iff.mp hf with rfl|hh
    · rcases hg with h|⟨t,ht,rfl⟩
      · exact Or.inr ⟨g,h,rfl⟩
      · rw [← add_assoc,profile_double,zero_add]
        exact Or.inl ht
    · rcases hg with h|⟨t,ht,rfl⟩
      · exact Or.inl (ok f hh g h)
      · exact Or.inr ⟨f+t,ok f hh t ht,add_left_comm _ _ _⟩

def portrait (g : Γ) : Profile := fun v => Q (sec g v)

theorem portrait_finite {S : Set Γ} (h : (portrait '' S).Finite) : S.Finite := by
  have t : (id '' S).Finite := by
    apply image_records id portrait h
    intro g _
    refine ⟨{g,a*g},(Set.finite_singleton _).insert _,?_⟩
    intro k _ e
    exact Q_detect k g (congrFun e)
  simpa using t

def signal (v : Node) (s : Γ) (p : Sing) : Profile := fun w =>
  if pref p.val (v ++ w).length = v ++ w then
    Q (sec s (List.replicate (v ++ w).length true)) else 0

theorem signals_finite (v : Node) {A : Set Sing} (h : A.Finite) :
    {z : Profile | ∃ s : Γ, DirectedGen s ∧ ∃ p ∈ A, z = signal v s p}.Finite := by
  have f : ({b,c,d} : Set Γ).Finite := ((Set.finite_singleton d).insert c).insert b
  apply ((f.prod h).image (fun x => signal v x.1 x.2)).subset
  rintro z ⟨s,hs,p,hp,rfl⟩
  exact ⟨(s,p),⟨hs,hp⟩,rfl⟩

theorem signal_zero {v : Node} {p : Sing} (hp : pref p.val v.length ≠ v) (s : Γ) :
    signal v s p = 0 := by
  funext w
  have ne : pref p.val (v ++ w).length ≠ v ++ w := by
    intro eq
    have t := List.prefix_iff_eq_take.mp (pref_prefix p.val
      (show v.length ≤ (v ++ w).length by simp))
    rw [pref_len,eq,List.take_left] at t
    exact hp t
  exact ite_eq_right ne

theorem portrait_add (v : Node) (g : Γ) {s : Γ} (e : DirectedGen s) :
    portrait (sec (s*g) v) = signal v s (shift g⁻¹ pole) + portrait (sec g v) := by
  funext w
  have eq : pref (shift g⁻¹ pole).val (v ++ w).length = v ++ w ↔
      run g (v ++ w) = List.replicate (v ++ w).length true := by
    rw [shift_pref,pole_pref,← (run_injective g).eq_iff,run_forth,eq_comm]
  simp only [portrait,Pi.add_apply,← sec_append,sec_mul,Q_mul,signal]
  rw [← run_append]
  split
  next h => rw [eq.mp h]
  next h =>
    have z : run g (v ++ w) ≠ List.replicate (run g (v ++ w)).length true := by
      rw [run_length]
      exact mt eq.mpr h
    rw [Q_off e _ z]

theorem portrait_swap (v : Node) (g : Γ) :
    portrait (sec (a*g) v) = portrait (sec g v) := by
  funext w
  simp only [portrait,← sec_append,sec_mul,Q_mul,Q_a_all,zero_add]

end G53
