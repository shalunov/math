import FirstMeeting
/-! The chosen small-model filter is fixed before the ambient generic.
Both cofinality statements refer to the very same internal sequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {H : Set M.obj} {G : Set V.obj} {a f : V.obj}

structure CofinalRows (e : Inclusion M V) (H : Set M.obj) (f : V.obj) : Prop where
  inside : ∀ n, V.mem n V.omega → ∃ q ∈ H, e.j q = V.app f n
  cofinal : ∀ p ∈ H, Chosen V f (e.j p)

theorem lift_refines (e : Inclusion M V) {p q : M.obj} (l : Refines (first M) p q) :
    Refines (first V) (e.j p) (e.j q) :=
  ⟨lift_valid e l.1,lift_valid e l.2.1,(transferSub e _ _).mpr l.2.2⟩

theorem Clash.lower_left {p q r : V.obj} (d : Clash V q p) (l : V.sub q r) :
    Clash V r p := by
  obtain ⟨x,y,z,b,c,t⟩ := d
  exact ⟨x,y,z,l _ b,c,t⟩

variable (e : Inclusion M V)

theorem chosen_iff (g : Generic (first M) H) (u : CofinalRows e H f)
    (p : M.obj) (hp : Valid M p) : Chosen V f (e.j p) ↔ p ∈ H := by
  refine ⟨?_,u.cofinal p⟩
  rintro ⟨n,hn,l⟩
  obtain ⟨q,hq,b⟩ := u.inside n hn
  rw [← b] at l
  exact g.weaker q hq p ⟨g.valid _ hq,hp,(transferSub e _ _).mp l.2.2⟩

theorem chosen_omission (g : Generic (first M) H) (u : CofinalRows e H f)
    {p : M.obj} (hp : Valid M p) (no : p ∉ H) : Omitted V f (e.j p) := by
  obtain ⟨D,d⟩ := decider_set M (pres M).carrier p
  obtain ⟨q,hq,t⟩ := Generic_meet g _ (decide_dense hp d)
  have w : Clash M q p := ((d _).mp t).2.resolve_left
    (fun l => no (g.weaker q hq p ⟨g.valid _ hq,hp,l⟩))
  obtain ⟨n,hn,l⟩ := u.cofinal q hq
  exact ⟨n,hn,Clash.lower_left ((clash_absolute e (g.valid _ hq) hp).mpr w) l.2.2⟩

theorem chosen_resolves (g : Generic (first M) H) (u : CofinalRows e H f) :
    Resolves V f (e.j (pres M).carrier) := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := (e.members _ _).mp hz
  have v : Valid M p := ((pres M).valid _).mp hp
  obtain ⟨D,d⟩ := decider_set V (pres V).carrier (e.j p)
  refine ⟨D,d,?_⟩
  by_cases k : p ∈ H
  · obtain ⟨n,hn,l⟩ := u.cofinal p k
    exact ⟨n,hn,(d _).mpr ⟨((pres V).valid _).mpr l.1,.inl l.2.2⟩⟩
  · obtain ⟨n,hn,t⟩ := chosen_omission e g u v k
    obtain ⟨q,hq,b⟩ := u.inside n hn
    have w : Valid V (V.app f n) := b ▸ lift_valid e (g.valid _ hq)
    exact ⟨n,hn,(d _).mpr ⟨((pres V).valid _).mpr w,.inr t⟩⟩

theorem chosen_covers (g : Generic (first M) H) (u : CofinalRows e H f) :
    CoversRoster V f (e.j (C M)) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
  obtain ⟨D,d,m⟩ := hit_dense hx
  obtain ⟨p,hp,h⟩ := Generic_meet g D m
  obtain ⟨y,b⟩ := ((d _).mp h).2
  obtain ⟨n,hn,l⟩ := u.cofinal _ hp
  obtain ⟨E,t,_⟩ := hit_dense ((lift_real e _).mpr hx)
  exact ⟨E,t,n,hn,(t _).mpr ⟨((pres V).valid _).mpr l.1,_,l.2.2 _ ((e.graph _ _ _).mpr b)⟩⟩

structure Induces (e : Inclusion M V) (H : Set M.obj) (f a : V.obj) : Prop where
  master : Master V f a
  rows : CofinalRows e H f
  covers : ∀ x, M.mem x (C M) → Has V a (e.j x)
  extendsEvery : ∀ p ∈ H, Refines (first V) a (e.j p)
  excluded : ∀ p, Valid M p → p ∉ H → Omitted V f (e.j p)
  trace : ∀ {G : Set V.obj}, Generic (first V) G → a ∈ G →
    ∀ p, Valid M p → (e.j p ∈ G ↔ p ∈ H)

theorem chosen_trace (g : Generic (first M) H) (d : Desc V f) (u : CofinalRows e H f) :
    ∃ a, Induces e H f a := by
  obtain ⟨a,h⟩ := master_exists d
  refine ⟨a,h,u,fun x hx => h.hits (chosen_covers e g u) _ ((e.mem _ _).mpr hx),
    ?_,fun _ hp no => chosen_omission e g u hp no,?_⟩
  · intro p hp
    obtain ⟨n,hn,l⟩ := u.cofinal _ hp
    exact (h.lower _ hn).trans l
  · intro G k ha p hp
    obtain ⟨D,w,t⟩ := chosen_resolves e g u (e.j p)
      ((e.mem _ _).mpr (((pres M).valid _).mpr hp))
    exact (h.trace_at (lift_valid e hp) w t k ha).trans (chosen_iff e g u p hp)

theorem Induces.exact_union {e : Inclusion M V} (h : Induces e H f a) (t : V.obj) :
    V.mem t a ↔ ∃ p ∈ H, V.mem t (e.j p) := by
  constructor
  · intro b
    obtain ⟨n,hn,c⟩ := (h.master.union _).mp b
    obtain ⟨p,hp,r⟩ := h.rows.inside _ hn
    exact ⟨p,hp,r.symm ▸ c⟩
  · rintro ⟨p,hp,b⟩
    exact (h.extendsEvery p hp).2.2 t b

end IU13B2.Dyadic.FirstTrace
