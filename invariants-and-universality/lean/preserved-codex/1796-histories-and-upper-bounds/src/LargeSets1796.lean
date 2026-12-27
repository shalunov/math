import MaximalFamily1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {W U A B L : M.obj}

theorem MaxFIP.sub (h : MaxFIP M W U) (a : M.mem A U) : M.sub A W :=
  (M.laws.power_spec _ _).mp (h.1 _ a)

theorem MaxFIP.force (h : MaxFIP M W U) (s : M.sub A W)
    (p : M.sub B U) (f : FiniteSet M B)
    (e : ∀ y, M.mem y W → (∀ b, M.mem b B → M.mem y b) → M.mem y A) : M.mem A U := by
  apply Classical.byContradiction
  intro n
  obtain ⟨C,q,g,no⟩ := h.2.2 _ s n
  have all : M.sub (M.sUnion (M.pair B C)) U := by
    intro x hx
    obtain ⟨a,ha,w⟩ := (M.laws.union_spec _ _).mp hx
    rcases (M.laws.pair_spec _ _ _).mp ha with rfl|rfl
    · exact p _ w
    · exact q _ w
  obtain ⟨y,hy,d⟩ := h.2.1 _ all (finite_union f g)
  exact no ⟨y,hy,e _ hy (fun _ a =>
    d _ ((M.laws.union_spec _ _).mpr ⟨B,(M.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩)),
    fun _ a => d _ ((M.laws.union_spec _ _).mpr ⟨C,(M.laws.pair_spec _ _ _).mpr (.inr rfl),a⟩)⟩

theorem MaxFIP.top (h : MaxFIP M W U) : M.mem W U :=
  h.force (fun _ p => p) (fun _ q => (M.laws.empty_spec _ q).elim) (empty_finite M) (fun _ p _ => p)

theorem MaxFIP.up (h : MaxFIP M W U) (a : M.mem A U) (s : M.sub A B) (b : M.sub B W) :
    M.mem B U := by
  apply h.force b (B := M.adjoin M.empty A) _ (finite_insert (empty_finite M))
  · exact fun _ _ p => s _ (p _ ((M.adjoin_iff _ _ _).mpr (.inr rfl)))
  · exact fun _ p => ((M.adjoin_iff _ _ _).mp p).elim
      (fun q => (M.laws.empty_spec _ q).elim) (fun e => e.symm ▸ a)

theorem MaxFIP.inter (h : MaxFIP M W U) (a : M.mem A U) (b : M.mem B U) :
    ∃ C, M.mem C U ∧ M.sub C A ∧ M.sub C B := by
  obtain ⟨C,c⟩ := M.cut A (M.env B) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change ∀ y, M.mem y C ↔ M.mem y A ∧ M.mem y B at c
  refine ⟨C,?_,fun _ e => ((c _).mp e).1,fun _ e => ((c _).mp e).2⟩
  apply h.force (fun _ e => h.sub a _ ((c _).mp e).1)
    (B := M.adjoin (M.adjoin M.empty A) B) _ (finite_insert (finite_insert (empty_finite M)))
  · intro x _ p
    exact (c _).mpr ⟨p _ ((M.adjoin_iff _ _ _).mpr
      (.inl ((M.adjoin_iff _ _ _).mpr (.inr rfl)))),p _ ((M.adjoin_iff _ _ _).mpr (.inr rfl))⟩
  · intro x hx
    rcases (M.adjoin_iff _ _ _).mp hx with t|rfl
    · exact ((M.adjoin_iff _ _ _).mp t).elim
        (fun q => (M.laws.empty_spec _ q).elim) (fun e => e.symm ▸ a)
    · exact b

theorem MaxFIP.either (h : MaxFIP M W U) (s : M.sub A W)
    (c : ∀ x, M.mem x B ↔ M.mem x W ∧ ¬M.mem x A) :
    M.mem A U ∨ M.mem B U := by
  by_cases a : M.mem A U
  · exact .inl a
  obtain ⟨C,p,f,q⟩ := h.2.2 _ s a
  exact .inr (h.force (fun _ b => ((c _).mp b).1) p f (fun x hx d =>
    (c _).mpr ⟨hx,fun e => q ⟨x,hx,e,d⟩⟩))

/-- Logical abbreviation, still witnessed by a single set in M. -/
def Large (M : ZFCModel.{0}) (U : M.obj) (P : M.obj → Prop) :=
  ∃ A, M.mem A U ∧ ∀ y, M.mem y A → P y

variable {P Q : M.obj → Prop}

theorem Large.mono (h : Large M U P) (t : ∀ y, P y → Q y) : Large M U Q := by
  obtain ⟨A,a,b⟩ := h
  exact ⟨A,a,fun _ hy => t _ (b _ hy)⟩

theorem Large.both (h : Large M U P) (t : Large M U Q) (u : MaxFIP M W U) :
    Large M U (fun y => P y ∧ Q y) := by
  obtain ⟨A,a,b⟩ := h
  obtain ⟨B,c,d⟩ := t
  obtain ⟨C,e,f,g⟩ := u.inter a c
  exact ⟨C,e,fun _ hy => ⟨b _ (f _ hy),d _ (g _ hy)⟩⟩

theorem Large.hit (h : Large M U P) (u : MaxFIP M W U) : ∃ y, M.mem y W ∧ P y := by
  obtain ⟨A,a,b⟩ := h
  have s : M.sub (M.adjoin M.empty A) U := fun _ p => ((M.adjoin_iff _ _ _).mp p).elim
    (fun t => (M.laws.empty_spec _ t).elim) (fun e => e.symm ▸ a)
  obtain ⟨y,hy,k⟩ := u.2.1 _ s (finite_insert (empty_finite M))
  exact ⟨y,hy,b _ (k _ ((M.adjoin_iff _ _ _).mpr (.inr rfl)))⟩

end IU1796.History
