import IU851Continuity
open IU16410 IU823FO
noncomputable section
namespace IU851
universe u
variable {M : Model.{u}}
open Classical

def Indicators (M : Model.{u}) (Y W κ : M.obj) :=
  ∀ t, M.mem t κ ↔ ∃ A, M.sub A Y ∧ t = M.ordered A (ind M W A)

def kappa (M : Model.{u}) (Y W : M.obj) := pick M.empty (Indicators M Y W)

theorem indicator_exists (Y W : M.obj) : ∃ κ, Indicators M Y W κ := by
  have v : V (base M) (ind M W) :=
    V.ite ((V.root M).mem (V.const W)) (V.const M.one) (V.const M.empty)
  obtain ⟨κ,e⟩ := replace (M.power Y) ((V.root M).ord v)
  exact ⟨κ,fun t => (e t).trans (exists_congr fun A =>
    and_congr (M.power_spec Y A) Iff.rfl)⟩

theorem indicator_spec (Y W : M.obj) : Indicators M Y W (kappa M Y W) := by
  obtain ⟨κ,h⟩ := indicator_exists (M:=M) Y W
  unfold kappa
  rw [pick_spec h (fun z hz => M.ext z κ fun t => (hz t).trans (h t).symm)]
  exact h

theorem kappa_read (W : M.obj) {Y A : M.obj} (ha : M.sub A Y) :
    read M (kappa M Y W) A = ind M W A :=
  graph_read (indicator_spec Y W) ha rfl

theorem kappa_one (W : M.obj) {Y A : M.obj} (ha : M.sub A Y) :
    read M (kappa M Y W) A = M.one ↔ M.mem A W := by
  rw [kappa_read W ha,mem_ind]

theorem kappa_zero (W : M.obj) {Y A : M.obj} (ha : M.sub A Y) :
    read M (kappa M Y W) A = M.empty ↔ ¬ M.mem A W := by
  rw [kappa_read W ha]
  unfold ind
  split
  · exact iff_of_false (one_ne_zero M) (fun no => no (by assumption))
  · exact iff_of_true rfl (by assumption)

theorem below_ind (W A : M.obj) (n d : N M) :
    Below M (ind M W A) n d ↔ M.mem A W ∧ n < d := by
  unfold ind Below
  split
  next h => simp [h]
  next h =>
    simp only [h,false_and,Ne.symm (one_ne_zero M),Sets.atPair,M.empty_spec]
    simp [Ne.symm (one_ne_zero M)]

theorem cup_large {Y W A B : M.obj} (h : Ultra M Y W) (ha : M.sub A Y) (hb : M.sub B Y) :
    M.mem (cup M A B) W ↔ M.mem A W ∨ M.mem B W := by
  have sub : M.sub (cup M A B) Y :=
    fun x hx => ((mem_cup A B x).mp hx).elim (ha x) (hb x)
  constructor
  · intro u
    rcases h.decide A ha with a|a
    · exact .inl a
    rcases h.decide B hb with b|b
    · exact .inr b
    obtain ⟨x,hx,k⟩ := choices h u (h.inter _ _ a b)
    obtain ⟨i,j⟩ := (mem_meet _ _ x).mp k
    exact (((mem_cup A B x).mp hx).elim ((mem_compl _ _ _).mp i).2
      ((mem_compl _ _ _).mp j).2).elim
  · rintro (a|b)
    · exact h.up _ _ a (fun x hx => (mem_cup _ _ x).mpr (.inl hx)) sub
    · exact h.up _ _ b (fun x hx => (mem_cup _ _ x).mpr (.inr hx)) sub

/-- Full internal probability law. Neither additivity nor completeness
of the input ultrafilter is a premise. -/
theorem kappa_probability {Y W : M.obj} (ad : AD M) (h : Ultra M Y W) :
    Probability M Y (fun A => M.sub A Y) (kappa M Y W) := by
  have yy : M.sub Y Y := fun _ a => a
  refine ⟨?_,?_,(kappa_zero W (empty_sub Y)).mpr h.bottom,
    (kappa_one W yy).mpr h.top,?_,?_⟩
  · intro t
    apply (indicator_spec Y W t).trans
    apply exists_congr
    intro A
    apply and_congr_right
    intro ha
    rw [kappa_read W ha]
  · intro A ha
    rw [kappa_read W ha]
    unfold ind
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · intro A B ha hb disj
    have sub : M.sub (cup M A B) Y :=
      fun x hx => ((mem_cup A B x).mp hx).elim (ha x) (hb x)
    rw [kappa_read W ha,kappa_read W hb,kappa_read W sub]
    by_cases a : M.mem A W
    · have b : ¬ M.mem B W := by
        intro b
        obtain ⟨x,hx,hb'⟩ := choices h a b
        exact disj x hx hb'
      exact .inr (.inl (by simp [ind,cup_large h ha hb,a,b]))
    · exact .inl (by simp [ind,cup_large h ha hb,a])
  · intro s A seq inc un n d _
    have ha : M.sub A Y := by
      intro x hx
      obtain ⟨i,hi⟩ := (un x).mp hx
      exact seq.2 i _ hi
    rw [kappa_read W ha,below_ind,membership_continuous ad h seq inc un]
    constructor
    · rintro ⟨⟨i,hi⟩,lt⟩
      exact ⟨i,by rw [kappa_read W (seq.2 i),below_ind]; exact ⟨hi,lt⟩⟩
    · rintro ⟨i,hi⟩
      rw [kappa_read W (seq.2 i),below_ind] at hi
      exact ⟨⟨i,hi.1⟩,hi.2⟩

theorem kappa_binary (Y W A : M.obj) (ha : M.sub A Y) :
    read M (kappa M Y W) A = M.empty ∨ read M (kappa M Y W) A = M.one := by
  rw [kappa_read W ha]
  unfold ind
  split
  · exact .inr rfl
  · exact .inl rfl

#print axioms kappa_probability
end IU851
