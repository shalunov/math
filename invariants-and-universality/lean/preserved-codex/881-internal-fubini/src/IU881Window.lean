import IU881OpenCode
/-! At word length k+m only the first m tests in a geometric
allocation can have a hit. Induct on the internal window length. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def window (G : M.obj) (i : N M) (p : N M → Prop) :=
  cut M (cross M M.omega (M.power M.omega)) fun z =>
    ∃ j, i ≤ j ∧ p j ∧ M.mem z (read M G j.v)

def finiteWindow (G : M.obj) (i m : N M) :=
  window G i (fun j => j < plus i m)

def totalWindow (M : Model.{u}) (G : M.obj) :=
  cut M (cross M M.omega (M.power M.omega)) fun z =>
    ∃ j : N M, M.mem z (read M G j.v)

theorem finiteV (G : M.obj) (u : Num A i) (v : Num A j) :
    V A fun t => finiteWindow G (i t) (j t) := by
  unfold finiteWindow window; apply vcut (V.const _); sets881

theorem finite_mem (G t : M.obj) (i m : N M) :
    M.mem t (finiteWindow G i m) ↔ M.mem t (cross M M.omega (M.power M.omega)) ∧
      ∃ j, i ≤ j ∧ j < plus i m ∧ M.mem t (read M G j.v) :=
  mem_cut _ (by sets881) _

theorem total_mem (M : Model.{u}) (G t : M.obj) :
    M.mem t (totalWindow M G) ↔ M.mem t (cross M M.omega (M.power M.omega)) ∧
      ∃ j : N M, M.mem t (read M G j.v) :=
  mem_cut _ (by sets881) _

theorem seen_le (s : seen M O w m) (l : m ≤ n) : seen M O w n := by
  refine ⟨fun i hi => ?_,?_⟩
  · obtain ⟨j,rfl,h⟩ := Slots.nat_covered s.1 hi
    exact tll h l
  · obtain ⟨i,u,v⟩ := s.2
    exact ⟨i,ll u l,v⟩

theorem seen_sub (e : M.sub O P) (s : seen M O w n) : seen M P w n := by
  obtain ⟨a,i,b,t,c,d⟩ := s
  exact ⟨a,i,b,t,e _ c,d⟩

theorem budget_sub (e : M.sub O P) (b : budget M P k) : budget M O k := by
  intro m
  obtain ⟨f,u,v⟩ := b m
  exact ⟨f,fun _ h => u _ (seen_sub e h),fun _ _ h t => v _ _ (seen_sub e h) (seen_sub e t)⟩

theorem finite_step (G : M.obj) (i m : N M) :
    M.sub (finiteWindow G i (S m)) (cup M (read M G i.v) (finiteWindow G (S i) m)) := by
  intro t ht
  obtain ⟨h,j,le,lt,q⟩ := (finite_mem _ _ _ _).mp ht
  apply cup_mem.mpr
  rcases le with e|l
  · subst j; exact .inl q
  · rw [ps,← sp] at lt
    exact .inr ((finite_mem _ _ _ _).mpr ⟨h,j,Sle.mpr l,lt,q⟩)

def allocated (G : M.obj) (k : N M) :=
  ∀ j : N M, budget M (read M G j.v) (S (plus k j))

theorem finite_budget (b : allocated H k) (m i : N M) :
    budget M (finiteWindow H i m) (plus k i) := by
  apply D.ind (r:=fun m => ∀ i, budget M (finiteWindow H i m) (plus k i)) _ _ _ m i
  · apply D.allN; apply budgetD
    · apply finiteV <;> fd
    · fd
  · intro j
    have e : M.sub (finiteWindow H j 0) M.empty := by
      intro t ht
      obtain ⟨_,l,u,v,_⟩ := (finite_mem _ _ _ _).mp ht
      rw [p0] at v
      exact (nlt u v).elim
    apply budget_sub e
    have no (x : M.obj) (n : N M) : ¬ seen M M.empty x n := by
      rintro ⟨_,_,_,_,z,_⟩; exact M.empty_spec _ z
    exact fun _ => ⟨M.empty,fun _ a => (no _ _ a).elim,fun _ _ a => (no _ _ a).elim⟩
  · intro l ih j
    have t := ih (S j)
    rw [ps] at t
    exact budget_sub (finite_step _ _ _) (budget_union (b j) t)

theorem all_budget (b : allocated H k) : budget M (totalWindow M H) k := by
  intro m
  have d := finite_budget b m 0
  rw [p0] at d
  obtain ⟨f,g,u⟩ := d m
  have step (x) (e : seen M (totalWindow M H) x (plus k m)) :
      seen M (finiteWindow H 0 m) x (plus k m) := by
    obtain ⟨v,l,h,t,w,a⟩ := e
    obtain ⟨p,j,q⟩ := (total_mem _ _ _).mp w
    have lt : j < m := by
      rcases split_lt j m with z|z
      · exact z
      · exact (seen_bottom (b j) x (seen_le ⟨v,l,h,t,q,a⟩ (monoR k z))).elim
    refine ⟨v,l,h,t,(finite_mem _ _ _ _).mpr ⟨p,j,zle _,?_,q⟩,a⟩
    rw [comm,p0]; exact lt
  exact ⟨f,fun _ e => g _ (step _ e),fun _ _ e h => u _ _ (step _ e) (step _ h)⟩

theorem all_hit (G : M.obj) (i : N M) (h : hit M (read M G i.v) X n) :
    hit M (totalWindow M G) X n := by
  obtain ⟨s,a,b,c⟩ := h
  exact ⟨s,(total_mem _ _ _).mpr ⟨in_cross n.ok
    ((M.power_spec _ _).mpr (fun _ x => Slots.nat_sub n _ (b _ x))),i,a⟩,b,c⟩

end IU881.Freeze
