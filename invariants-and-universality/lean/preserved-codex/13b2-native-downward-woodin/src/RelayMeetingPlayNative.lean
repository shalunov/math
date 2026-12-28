import RelayMeetingFiniteNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {f g n m x y u v : V.obj}

theorem FiniteMeeting.restrict (h : FiniteMeeting V f g n x y)
    (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g) (hn : V.mem n V.omega)
    (hm : V.mem m V.omega) (s : V.sub m n)
    (a : InternalPrefix V m x u) (b : InternalPrefix V m y v) :
    FiniteMeeting V f g m u v := by
  have kn := V.omega_ord.1 _ hn
  have km := V.omega_ord.1 _ hm
  have rx := (V.laws.power_spec _ _).mpr (fun _ j => kn _ (h.1 _ j))
  have ry := (V.laws.power_spec _ _).mpr (fun _ j => kn _ (h.2.1 _ j))
  have ru := a.real km
  have rv := b.real km
  refine FiniteMeeting.fromBits f₀ g₀ km
     (fun _ j => ((a _).mp j).1) (fun _ j => ((b _).mp j).1) ?_
  intro i hi
  have wi := km _ hi
  have ti := V.omega_ord.2.1 m hm i hi
  have si : V.sub (V.succ i) m := by
    intro j p
    rcases (V.mem_succ _ _).mp p with jj|ee
    · exact ti _ jj
    · exact ee ▸ hi
  have ax (j) (hj : V.mem j m) : V.mem j u ↔ V.mem j x := (a j).trans (and_iff_right hj)
  have by' (j) (hj : V.mem j m) : V.mem j v ↔ V.mem j y := (b j).trans (and_iff_right hj)
  have ff := f₀.2 _ wi y v ry rv (fun j hj => (by' _ (ti _ hj)).symm)
  have gg := g₀.2 _ wi x u rx ru (fun j hj => (ax _ (si _ hj)).symm)
  exact ⟨(ax _ hi).trans ((h.bits f₀ g₀ _ (s _ hi)).1.trans ff),
    (by' _ hi).trans ((h.bits f₀ g₀ _ (s _ hi)).2.trans gg)⟩

theorem FiniteMeeting.unique (h : FiniteMeeting V f g n x y)
    (h' : FiniteMeeting V f g n u v) (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g)
    (hn : V.mem n V.omega) : x = u ∧ y = v := by
  classical
  have kn := V.omega_ord.1 _ hn
  have rx := (V.laws.power_spec _ _).mpr (fun _ j => kn _ (h.1 _ j))
  have ry := (V.laws.power_spec _ _).mpr (fun _ j => kn _ (h.2.1 _ j))
  have ru := (V.laws.power_spec _ _).mpr (fun _ j => kn _ (h'.1 _ j))
  have rv := (V.laws.power_spec _ _).mpr (fun _ j => kn _ (h'.2.1 _ j))
  obtain ⟨D,d⟩ := V.cut n (push x (push y (push u (V.env v))))
    (fun s => ¬(V.mem (s 0) (s 1) ↔ V.mem (s 0) (s 3)) ∨
      ¬(V.mem (s 0) (s 2) ↔ V.mem (s 0) (s 4))) (by sets16410)
  change ∀ i, V.mem i D ↔ V.mem i n ∧
    (¬(V.mem i x ↔ V.mem i u) ∨ ¬(V.mem i y ↔ V.mem i v)) at d
  have no_bad : D = V.empty := by
    apply Classical.byContradiction
    intro q
    obtain ⟨i,id,first⟩ := V.laws.foundation D q
    have ino := ((d _).mp id).1
    have iw := kn _ ino
    have ti := V.omega_ord.2.1 n hn i ino
    have earlier (j) (ji : V.mem j i) :
        (V.mem j x ↔ V.mem j u) ∧ (V.mem j y ↔ V.mem j v) := by
      have q' : ¬(¬(V.mem j x ↔ V.mem j u) ∨ ¬(V.mem j y ↔ V.mem j v)) :=
        fun e => first j ji ((d _).mpr ⟨ti _ ji,e⟩)
      exact ⟨Classical.byContradiction (fun t => q' (.inl t)),Classical.byContradiction (fun t => q' (.inr t))⟩
    have ff := f₀.2 _ iw y v ry rv (fun j j₀ => (earlier _ j₀).2)
    have xx := ((h.bits f₀ g₀ _ ino).1.trans ff).trans (h'.bits f₀ g₀ _ ino).1.symm
    have gg := g₀.2 _ iw x u rx ru (fun j j₀ => by
      rcases (V.mem_succ _ _).mp j₀ with e|rfl
      · exact (earlier _ e).1
      · exact xx)
    have yy := ((h.bits f₀ g₀ _ ino).2.trans gg).trans (h'.bits f₀ g₀ _ ino).2.symm
    exact ((d _).mp id).2.elim (fun p => p xx) (fun p => p yy)
  have ok (i) (r : V.mem i n) :
      (V.mem i x ↔ V.mem i u) ∧ (V.mem i y ↔ V.mem i v) := by
    have q : ¬(¬(V.mem i x ↔ V.mem i u) ∨ ¬(V.mem i y ↔ V.mem i v)) :=
      fun s => V.laws.empty_spec _ (no_bad ▸ (d _).mpr ⟨r,s⟩)
    exact ⟨Classical.byContradiction (fun t => q (.inl t)),Classical.byContradiction (fun t => q (.inr t))⟩
  refine ⟨V.laws.ext _ _ ?_,V.laws.ext _ _ ?_⟩
  · intro i
    exact ⟨fun r => ((ok _ (h.1 _ r)).1).mp r,fun r => ((ok _ (h'.1 _ r)).1).mpr r⟩
  · intro i
    exact ⟨fun r => ((ok _ (h.2.1 _ r)).2).mp r,fun r => ((ok _ (h'.2.1 _ r)).2).mpr r⟩

def playBit (V : ZFCModel.{0}) (f g i : V.obj) (left : Bool) : Prop :=
  ∃ m x y, m = V.succ i ∧ FiniteMeeting V f g m x y ∧
    V.mem i (if left then x else y)

theorem play_bit_definable (V : ZFCModel.{0}) (left : Bool) :
    V.D (fun s => playBit V (s 1) (s 2) (s 0) left) := by
  cases left <;> unfold playBit FiniteMeeting Sets.sub <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    sets16410

theorem finite_meeting_bit (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g)
    {j : V.obj} (hj : V.mem j V.omega) (hn : V.mem n V.omega)
    (s : V.sub (V.succ j) n) (h : FiniteMeeting V f g n x y) (l : Bool) :
    playBit V f g j l ↔ V.mem j (if l then x else y) := by
  have e := V.laws.infinity.1.2 _ hj
  have r : V.mem j (V.succ j) := (V.mem_succ _ _).mpr (Or.inr rfl)
  obtain ⟨a,ha,_⟩ := InternalPrefix.exists_unique V (V.succ j) x
  obtain ⟨b,hb,_⟩ := InternalPrefix.exists_unique V (V.succ j) y
  have z := h.restrict f₀ g₀ hn e s ha hb
  have out : V.mem j (if l then a else b) ↔ V.mem j (if l then x else y) := by
    cases l
    · exact (hb _).trans (and_iff_right r)
    · exact (ha _).trans (and_iff_right r)
  refine ⟨?_,fun v => ⟨_,a,b,rfl,z,out.mpr v⟩⟩
  rintro ⟨m,c,d,rfl,t,k⟩
  obtain ⟨rfl,rfl⟩ := t.unique z f₀ g₀ e
  exact out.mp k

/-- The two internally represented causal strategies have an actual joint
play in their original interpreted world, without external well-foundedness. -/
theorem internal_strategies_meet (f₀ : LeadCausal V f) (g₀ : ReplyCausal V g) :
    ∃ x y, V.mem x (V.power V.omega) ∧ V.mem y (V.power V.omega) ∧
      V.app f y = x ∧ V.app g x = y := by
  obtain ⟨x,hx⟩ := V.cut V.omega (push f (V.env g))
    (fun s => playBit V (s 1) (s 2) (s 0) true) (play_bit_definable V true)
  obtain ⟨y,hy⟩ := V.cut V.omega (push f (V.env g))
    (fun s => playBit V (s 1) (s 2) (s 0) false) (play_bit_definable V false)
  change ∀ i, V.mem i x ↔ V.mem i V.omega ∧ playBit V f g i true at hx
  change ∀ i, V.mem i y ↔ V.mem i V.omega ∧ playBit V f g i false at hy
  have rx := (V.laws.power_spec _ _).mpr (fun _ r => ((hx _).mp r).1)
  have ry := (V.laws.power_spec _ _).mpr (fun _ r => ((hy _).mp r).1)
  have rr := (V.laws.power_spec _ _).mp ((f₀.1.2 _ ry).1)
  have ss := (V.laws.power_spec _ _).mp ((g₀.1.2 _ rx).1)
  have eqs (i) (wi : V.mem i V.omega) :
      (V.mem i (V.app f y) ↔ V.mem i x) ∧ (V.mem i (V.app g x) ↔ V.mem i y) := by
    have si := V.laws.infinity.1.2 _ wi
    have ri : V.mem i (V.succ i) := (V.mem_succ _ _).mpr (Or.inr rfl)
    obtain ⟨u,v,mv⟩ := finite_meeting_every f₀ g₀ si
    have ru := (V.laws.power_spec _ _).mpr (fun _ j => V.omega_ord.1 _ si _ (mv.1 _ j))
    have rv := (V.laws.power_spec _ _).mpr (fun _ j => V.omega_ord.1 _ si _ (mv.2.1 _ j))
    have cmp (j) (ji : V.mem j (V.succ i)) :
        (V.mem j x ↔ V.mem j u) ∧ (V.mem j y ↔ V.mem j v) := by
      have jw := V.omega_ord.1 _ si _ ji
      have sub : V.sub (V.succ j) (V.succ i) := by
        intro k kj
        rcases (V.mem_succ _ _).mp kj with a|rfl
        · exact V.omega_ord.2.1 _ si _ ji _ a
        · exact ji
      exact ⟨((hx _).trans (and_iff_right jw)).trans (finite_meeting_bit f₀ g₀ jw si sub mv true),
        ((hy _).trans (and_iff_right jw)).trans (finite_meeting_bit f₀ g₀ jw si sub mv false)⟩
    have ff := f₀.2 _ wi y v ry rv (fun j ji => (cmp _ ((V.mem_succ _ _).mpr (Or.inl ji))).2)
    have gg := g₀.2 _ wi x u rx ru (fun j ji => (cmp _ ji).1)
    have d := mv.bits f₀ g₀ _ ri
    exact ⟨ff.trans (d.1.symm.trans (cmp _ ri).1.symm),
      gg.trans (d.2.symm.trans (cmp _ ri).2.symm)⟩
  refine ⟨x,y,rx,ry,V.laws.ext _ _ ?_,V.laws.ext _ _ ?_⟩
  · intro j
    exact ⟨fun h => (eqs _ (rr _ h)).1.mp h,fun h => (eqs _ ((hx _).mp h).1).1.mpr h⟩
  · intro j
    exact ⟨fun h => (eqs _ (ss _ h)).2.mp h,fun h => (eqs _ ((hy _).mp h).1).2.mpr h⟩

end IU13B2.Dyadic.InternalTree.Loom
