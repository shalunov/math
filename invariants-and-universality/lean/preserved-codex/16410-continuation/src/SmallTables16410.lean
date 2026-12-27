import StageHost16410
/-! A bounded set of codes for the full collection of stages below K.
Closure under each finite power-set iterate uses the actual aleph sequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {A B C k l : M.obj}

def tower (M : ZFCModel.{0}) : Nat → M.obj → M.obj
  | 0, a => a
  | n+1, a => M.power (tower M n a)

theorem power_df {X : Type} {D : M.Ctx X} {f} (u : DF D f) :
    DF D (fun x => M.power (f x)) := by
  apply DF.graph
  have h : DP (bindC D) (fun x => ∀ z, M.mem z x.2 ↔ M.sub z (f x.1)) :=
    DP.every ((DP.mem (DF.here _) (DF.here _).up).iff (DP.sub (DF.here _) u.up.up))
  exact h.congr fun x => ⟨fun p => M.laws.ext _ _ fun z =>
    (p z).trans (M.laws.power_spec _ _).symm,fun e z => e.symm ▸ M.laws.power_spec _ z⟩

theorem tower_df {X : Type} {D : M.Ctx X} {f} (n : Nat) (u : DF D f) :
    DF D (fun x => tower M n (f x)) := by
  induction n with
  | zero => exact u
  | succ n ih => exact power_df ih

theorem tower_sub (n : Nat) (u : M.sub A B) : M.sub (tower M n A) (tower M n B) := by
  induction n with
  | zero => exact u
  | succ n ih =>
    exact fun _ m => (M.laws.power_spec _ _).mpr (fun x a => ih _ ((M.laws.power_spec _ _).mp m x a))

theorem tower_trans (n : Nat) (u : M.isTrans A) : M.isTrans (tower M n A) := by
  induction n with
  | zero => exact u
  | succ n ih => exact fun _ h _ p =>
      (M.laws.power_spec _ _).mpr (ih _ ((M.laws.power_spec _ _).mp h _ p))

theorem up {m n : Nat} (u : M.isTrans A) (v : m ≤ n) :
    M.sub (tower M m A) (tower M n A) := by
  induction v with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => (M.laws.power_spec _ _).mpr (tower_trans _ u _ (ih _ h))

theorem ordered_up {n : Nat} (a : M.mem B (tower M n A)) (b : M.mem C (tower M n A)) :
    M.mem (M.ordered B C) (tower M (n+2) A) := by
  have e {X Y} (x : M.mem X (tower M n A)) (y : M.mem Y (tower M n A)) :
      M.mem (M.pair X Y) (M.power (tower M n A)) := by
    apply (M.laws.power_spec _ _).mpr
    intro z h
    exact ((M.laws.pair_spec _ _ _).mp h).elim (fun p => p.symm ▸ x) (fun p => p.symm ▸ y)
  apply (M.laws.power_spec _ _).mpr
  intro z h
  exact ((M.laws.pair_spec _ _ _).mp h).elim (fun p => p.symm ▸ e a a) (fun p => p.symm ▸ e a b)

theorem larger_card (h : M.mem k M.K) :
    ∃ l, M.InfiniteCard l ∧ M.mem l M.K ∧ M.mem k l := by
  obtain ⟨a,ha,inf,_,cof⟩ := M.aleph_cofinal _ _
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  obtain ⟨i,m,t⟩ := cof _ h
  exact ⟨_,inf i m,(ha.2 _ m).1,t⟩

theorem strong_limit (g : M.GCH) (s : M.AtMost A k) (h : M.mem k M.K) :
    ∃ l, M.InfiniteCard l ∧ M.mem l M.K ∧ M.AtMost (M.power A) l := by
  obtain ⟨c,hc,m,t⟩ := larger_card h
  obtain ⟨d,hd,q,v⟩ := larger_card m
  obtain ⟨b,n,p⟩ := g c hc
  have le : M.sub b d := (n.2.2 d hd.1 v).elim (fun e => e.symm ▸
    (show M.sub d d from fun _ a => a)) (hd.1.1.1 _)
  exact ⟨d,hd,q,ZFCModel.trans (power_mono (ZFCModel.trans s (sub_bound (hc.1.1.1 _ t))))
    (ZFCModel.trans (small_of_equinum p) (sub_bound le))⟩

theorem tower_bound (g : M.GCH) (h : M.mem k M.K) (n : Nat) :
    ∃ l, M.mem l M.K ∧ M.AtMost (tower M n k) l := by
  induction n with
  | zero => exact ⟨k,h,M.refl_bound k⟩
  | succ n ih =>
    obtain ⟨_,t,s⟩ := ih
    obtain ⟨l,_,m,v⟩ := strong_limit g s t
    exact ⟨l,m,v⟩

theorem all_stages (g : M.GCH) (n : Nat) :
    ∃ U, M.AtMost U M.K ∧ ∀ p, M.mem p U ↔ ∃ i, M.mem i M.K ∧ M.mem p (tower M n i) := by
  obtain ⟨U,u⟩ := M.defineSet (tower M n M.K) (fun p =>
    ∃ i, M.mem i M.K ∧ M.mem p (tower M n i))
    (by apply DP.some; apply DP.both; · stage16410
        exact DP.mem DF.input1 (tower_df n (DF.here _)))
  obtain ⟨r,t⟩ := M.defineRel M.K U (fun i p => M.mem p (tower M n i))
    (DP.mem (DF.here _) (tower_df n DF.here1))
  have e (p) : M.mem p U ↔ ∃ i, M.mem i M.K ∧ M.mem p (tower M n i) :=
    (u p).trans ⟨And.right,fun ⟨i,l,s⟩ =>
      ⟨tower_sub n (M.laws.K_spec.1.1.1.1 _ l) _ s,i,l,s⟩⟩
  refine ⟨U,cover_bound (r := r) M.laws.K_spec.1 (M.refl_bound _) ?_ ?_,e⟩
  · intro p h
    obtain ⟨i,l,s⟩ := (e p).mp h
    exact ⟨i,l,(t.2 _ _ l h).mpr s⟩
  · intro i m X w
    obtain ⟨l,q,b⟩ := tower_bound g m n
    have a : M.sub X (tower M n i) := fun x h =>
      (t.2 _ _ m ((w _).mp h).1).mp ((w _).mp h).2
    exact ZFCModel.trans (sub_bound a) (ZFCModel.trans b (sub_bound (M.laws.K_spec.1.1.1.1 _ q)))

end IU16410.Stage
