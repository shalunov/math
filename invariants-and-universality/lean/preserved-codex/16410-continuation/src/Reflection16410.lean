import ReflectionBounds16410
/-! Reflection from the whole definable class to a set level. The use
of finite support is external only for a fixed, standard formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {A R : M.obj}

def width : Formula → Nat
  | .eq i j | .mem i j => max i j + 1
  | .bot => 0
  | .imp p q => max (width p) (width q)
  | .all p => width p

theorem support (p : Formula) (e v : Nat → M.obj) (h : ∀ n, n<width p → e n=v n) :
    sat M e p ↔ sat M v p := by
  induction p generalizing e v with
  | eq i j =>
    simp only [width] at h
    rw [sat,sat,h i (Nat.lt_succ_of_le (le_max_left _ _)),h j (Nat.lt_succ_of_le (le_max_right _ _))]
  | mem i j =>
    simp only [width] at h
    rw [sat,sat,h i (Nat.lt_succ_of_le (le_max_left _ _)),h j (Nat.lt_succ_of_le (le_max_right _ _))]
  | bot => exact Iff.rfl
  | imp p q s t =>
    exact imp_congr (s e v fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
      (t e v fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))
  | all p ih =>
    rw [sat,sat]
    refine forall_congr' fun x => imp_congr Iff.rfl (ih _ _ ?_)
    rintro (_|n) hn
    · rfl
    exact h _ (lt_trans (Nat.lt_succ_self n) hn)

theorem code_prefix (n : Nat) (e : Nat → M.obj) (h : ∀ i, i≤n → M.mem (e i) A) :
    ∃ s, M.mem s (seq M A) ∧ ∀ i, i≤n → read M s i=e i := by
  induction n generalizing e with
  | zero =>
    obtain ⟨s,u,r⟩ := simple (h 0 le_rfl)
    exact ⟨s,u,fun i hi => by have z := Nat.eq_zero_of_le_zero hi; subst i;exact r⟩
  | succ n ih =>
    obtain ⟨s,w,d⟩ := ih (fun i => e (i+1)) (fun i hi => h _ (Nat.succ_le_succ hi))
    obtain ⟨t,m,q,u⟩ := extend_seq w (h _ (Nat.zero_le _))
    refine ⟨t,m,?_⟩
    rintro (_|i) a
    · exact q
    exact (u _ (idx_nat M i)).trans (d i (Nat.le_of_succ_le_succ a))

theorem bounded_prefix (o : ∀ i, M.mem i R → M.Ordinal i)
    (e : Nat → M.obj) (h : ∀ i, M.mem (e i) (L M (M.sUnion R))) (n : Nat) :
    ∃ j, M.mem j R ∧ ∀ i, i≤n → M.mem (e i) (L M j) := by
  have one (i) : ∃ j, M.mem j R ∧ M.mem (e i) (L M j) := by
    obtain ⟨k,u,v⟩ := (mem_L (union_ord o) _).mp (h i)
    obtain ⟨j,a,b⟩ := (M.laws.union_spec _ _).mp u
    exact ⟨j,a,(mem_L (o _ a) _).mpr ⟨_,b,v⟩⟩
  induction n with
  | zero =>
    obtain ⟨j,a,b⟩ := one 0
    exact ⟨j,a,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact b⟩
  | succ n ih =>
    obtain ⟨i,s,t⟩ := ih
    obtain ⟨j,a,b⟩ := one (n+1)
    have top : ∃ k, M.mem k R ∧ M.sub i k ∧ M.sub j k := by
      rcases compare_ord (o _ s) (o _ a) with rfl|p|p
      · exact ⟨_,s,fun _ q => q,fun _ q => q⟩
      · exact ⟨_,a,(o _ a).1 _ p,fun _ q => q⟩
      exact ⟨_,s,fun _ q => q,(o _ s).1 _ p⟩
    obtain ⟨k,u,v,l⟩ := top
    refine ⟨k,u,fun x hx => ?_⟩
    rcases Nat.eq_or_lt_of_le hx with rfl|r
    · exact L_subset (o _ a) (o _ u) l _ b
    exact L_subset (o _ s) (o _ u) v _ (t x (Nat.le_of_lt_succ r))

theorem reflect_at (o : ∀ i, M.mem i R → M.Ordinal i) (p : Formula)
    (c : ∀ i, M.mem i R → ∃ j, M.mem j R ∧ M.mem i j ∧ bounds M i j p)
    (e : Nat → M.obj) (h : ∀ i, M.mem (e i) (L M (M.sUnion R))) :
    relHolds M (L M (M.sUnion R)) e p ↔ sat M e p := by
  induction p generalizing e with
  | imp p q u v =>
    have a := u (by
      intro i hi; obtain ⟨j,m,w,t⟩ := c i hi; exact ⟨j,m,w,t.1⟩) e h
    have b := v (by
      intro i hi; obtain ⟨j,m,w,t⟩ := c i hi; exact ⟨j,m,w,t.2⟩) e h
    exact imp_congr a b
  | all p ih =>
    let U := L M (M.sUnion R)
    have equiv (x) (m : M.mem x U) : relHolds M U (push x e) p ↔ sat M (push x e) p := by
      apply ih (by intro i hi; obtain ⟨j,u,v,t⟩ := c i hi; exact ⟨j,u,v,t.1⟩)
      rintro (_|n)
      · exact m
      exact h n
    rw [relHolds,sat]
    constructor
    · intro u x hx
      by_contra bad
      obtain ⟨i,a,z⟩ := bounded_prefix o e h (width p)
      obtain ⟨s,t,w⟩ := code_prefix (width p) e z
      have eq (y) : sat M (push y (read M s)) p ↔ sat M (push y e) p := by
        apply support
        rintro (_|n) hn
        · rfl
        exact w _ (Nat.le_of_lt (lt_trans (Nat.lt_succ_self n) hn))
      obtain ⟨j,m,_,b⟩ := c _ a
      obtain ⟨y,r,f⟩ := b.2 s t ⟨x,hx,fun k => bad ((eq _).mp k)⟩
      have v := L_subset (o _ m) (union_ord o)
        (fun _ l => (M.laws.union_spec _ _).mpr ⟨_,m,l⟩) _ r
      exact f ((eq _).mpr ((equiv y v).mp (u y v)))
    exact fun u x m => (equiv x m).mpr (u x ⟨_,union_ord o,m⟩)
  | _ => exact Iff.rfl

theorem reflection (a : M.Ordinal A) (p : Formula) :
    ∃ j, M.Ordinal j ∧ M.sub A j ∧ ∀ e, (∀ i, M.mem (e i) (L M j)) →
      (relHolds M (L M j) e p ↔ sat M e p) := by
  obtain ⟨R,m,o,c⟩ := bounds_orbit a p
  exact ⟨M.sUnion R,union_ord o,fun x h => (M.laws.union_spec _ _).mpr ⟨A,m,h⟩,
    reflect_at o p c⟩
end IU16410.Construct
