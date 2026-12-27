import RN223Joint
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}
variable {p q L R : M.obj}

/-- A raw lift can have a different input space and arbitrary pointwise
behavior. Only the one-coordinate internal degree law is prescribed. -/
def Raw (M : Model.{u}) (R t : M.obj) := degree (view M (read M R t))

def Matches (M : Model.{u}) (I a Y L R : M.obj) :=
  ∀ b, Typical M I (fun r => M.mem (Output M I a Y r) b) ↔
    Typical M L (fun t => M.mem (Raw M R t) b)

def Lift (M : Model.{u}) (I J a H L R : M.obj) :=
  ∀ j, M.mem j J → Matches M I a (read M H j) L (read M R j)

theorem marginal (y : OneOutput M I Y) (h : Matches M I a Y L R)
    (P : M.obj → Prop) (d : D (base M) P) :
    Typical M I (fun r => P (Output M I a Y r)) ↔ Typical M L (fun t => P (Raw M R t)) := by
  obtain ⟨b,e⟩ := sep (degreeSpace M) d
  have m (r) : M.mem (Output M I a Y r) (degreeSpace M) := by
    obtain ⟨x,v⟩ := y _ (draw_degrees M I a r)
    unfold Output
    rw [← v]
    exact degree_bound x
  refine (typical_congr (Q:=fun r => M.mem (Output M I a Y r) b)
    (fun r _ => ((e _).trans (and_iff_right (m r))).symm)).trans ((h _).trans ?_)
  exact typical_congr fun t _ => (e _).trans (and_iff_right (degree_bound _))

def Band (M : Model.{u}) (n : N M) (T : M.obj) :=
  ∀ z, M.mem z T ↔ ∃ m : N M, z = (cp n m).v

theorem band (M : Model.{u}) (n : N M) : ∃ T, Band M n T := by
  obtain ⟨T,e⟩ := sep M.omega (p:=fun z => ∃ k : N M, z = (cp n k).v) (by fu)
  refine ⟨T,fun z => (e _).trans ⟨And.right,?_⟩⟩
  rintro ⟨k,rfl⟩
  exact ⟨N.ok _,k,rfl⟩

variable {T : M.obj} {n m : N M}

theorem band_sub (h : Band M n T) : M.sub T M.omega := by
  intro z hz
  obtain ⟨k,rfl⟩ := (h _).mp hz
  exact N.ok _

theorem inside (h : Band M n T) (p i : M.obj) : M.mem (addr M p n i) T :=
  (h _).mpr ⟨_,rfl⟩

theorem outside (h : Band M n T) (ne : m ≠ n) (p i : M.obj) : ¬ M.mem (addr M p m i) T := by
  intro u
  obtain ⟨k,e⟩ := (h _).mp u
  exact ne (cp_inj (N.ext e)).1

theorem part (h : Band M n T) : Complement M M.omega (diff M M.omega T) T :=
  swap_part (band_sub h) (diff_spec _ _ _)

theorem copy_inside (h : Band M n T) (I p r t : M.obj) :
    copy M I p n (splice M M.omega (diff M M.omega T) r t) = copy M I p n t := by
  apply sel_congr (vaddr M p n)
  intro i _
  rw [splice_at (band_sub h _ (inside h p i)),
    ite_eq_right (fun e => ((diff_spec _ _ _ _).mp e).2 (inside h p i))]

theorem copy_outside (h : Band M n T) (ne : m ≠ n) (I p r t : M.obj) :
    copy M I p m (splice M M.omega (diff M M.omega T) r t) = copy M I p m r := by
  apply sel_congr (vaddr M p m)
  intro i _
  have e : M.mem (addr M p m i) (diff M M.omega T) :=
    (diff_spec _ _ _ _).mpr ⟨N.ok _,outside h ne p i⟩
  rw [splice_at ((diff_spec _ _ _ _).mp e).1,ite_eq_left e]

theorem band_compare (sec : Sections M) (y : OneOutput M I Y) (h : Matches M I a Y L R)
    (hp : Emb M I p) (hq : Emb M L q) (u : Band M n T)
    (P : M.obj → Prop) (d : D (base M) P)
    (l : D (base M) (fun t => P (Output M I a Y (copy M I p n t))))
    (v : D (base M) (fun t => P (Raw M R (copy M L q n t)))) :
    Typical M T (fun t => P (Output M I a Y (copy M I p n t))) ↔
    Typical M T (fun t => P (Raw M R (copy M L q n t))) := by
  have z := countable_sub (countable_omega M) (band_sub u)
  have left : Into M I T (addr M p n) :=
    ⟨vaddr _ _ _,fun i _ => inside u p i,(into_copy hp n).2.2⟩
  have right : Into M L T (addr M q n) :=
    ⟨vaddr _ _ _,fun i _ => inside u q i,(into_copy hq n).2.2⟩
  exact (pull_iff sec z left (P:=fun r => P (Output M I a Y r)) l).trans
    ((marginal y h P d).trans (pull_iff sec z right (P:=fun t => P (Raw M R t)) v).symm)

/-- One independent replacement in arbitrary coded events, with no
restriction on their behavior on the remaining bands. -/
theorem substitute (sec : Sections M) (y : OneOutput M I Y) (h : Matches M I a Y L R)
    (hp : Emb M I p) (hq : Emb M L q) (n : N M) (P : M.obj → M.obj → Prop)
    (code : ∀ r, D (base M) (P r))
    (left : ∀ r, D (base M) (fun t => P r (Output M I a Y (copy M I p n t))))
    (right : ∀ r, D (base M) (fun t => P r (Raw M R (copy M L q n t))))
    (l : D (base M) (fun t => P t (Output M I a Y (copy M I p n t))))
    (v : D (base M) (fun t => P t (Raw M R (copy M L q n t))))
    (rest : ∀ T, Band M n T → ∀ r t z,
      P (splice M M.omega (diff M M.omega T) r t) z ↔ P r z) :
    Typical M M.omega (fun t => P t (Output M I a Y (copy M I p n t))) ↔
    Typical M M.omega (fun t => P t (Raw M R (copy M L q n t))) := by
  obtain ⟨T,u⟩ := band M n
  have sub : M.sub (diff M M.omega T) M.omega := fun _ a => ((diff_spec _ _ _ _).mp a).1
  rw [section_iff sec (countable_omega M) sub (part u) l,
      section_iff sec (countable_omega M) sub (part u) v]
  apply typical_congr
  intro r _
  simp only [rest T u,copy_inside u]
  exact band_compare sec y h hp hq u (P r) (code r) (left r) (right r)

end IU223FO
