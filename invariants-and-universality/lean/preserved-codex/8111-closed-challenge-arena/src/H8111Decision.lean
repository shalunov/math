import H8111Retention

/-! The internal partition at length 2k+2 and readback of the pulled-back payoff from that finite cut. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


def Yes (T : Tree M) (U : M.obj) (k : N M) (z : M.obj) :=
  Success T U (carried T z (reply k)) (plain z (finish k)) (carried T z (finish k))

def No (T : Tree M) (U : M.obj) (k : N M) (z : M.obj) :=
  Failure T U (carried T z (reply k)) (plain z (finish k)) (carried T z (finish k))

def positive (T : Tree M) (U : M.obj) (k : N M) :=
  Chart.part M (histories T U k) (fun z => size T z = finish k ∧ Yes T U k z)
def negative (T : Tree M) (U : M.obj) (k : N M) :=
  Chart.part M (histories T U k) (fun z => size T z = finish k ∧ No T U k z)

theorem positive_iff (T : Tree M) (U : M.obj) (k : N M) (z : M.obj) :
    M.mem z (positive T U k) ↔ Run T U k (finish k) z ∧ Yes T U k z := by
  let x := V.root M
  have d : D (base M) (fun z => size T z = finish k ∧ Yes T U k z) :=
    ((sizeD T x).eq (Num.const _)).and (successD T U (carriedD T x (Num.const _))
      (plainD x (Num.const _)) (carriedD T x (Num.const _)))
  rw [positive,Chart.part_spec d,history_iff]
  exact ⟨fun ⟨a,l,v⟩ => ⟨l ▸ a,v⟩,fun ⟨a,v⟩ =>
    ⟨(history_iff _ _ _ _).mp a.node,a.1.length,v⟩⟩

theorem negative_iff (T : Tree M) (U : M.obj) (k : N M) (z : M.obj) :
    M.mem z (negative T U k) ↔ Run T U k (finish k) z ∧ No T U k z := by
  let x := V.root M
  have d : D (base M) (fun z => size T z = finish k ∧ No T U k z) :=
    ((sizeD T x).eq (Num.const _)).and (failureD T U (carriedD T x (Num.const _))
      (plainD x (Num.const _)) (carriedD T x (Num.const _)))
  rw [negative,Chart.part_spec d,history_iff]
  exact ⟨fun ⟨a,l,v⟩ => ⟨l ▸ a,v⟩,fun ⟨a,v⟩ =>
    ⟨(history_iff _ _ _ _).mp a.node,a.1.length,v⟩⟩

theorem partition (ac : Brief824.Relative.choice M.toSets) (c : ClosedPayoff T U)
    (k : N M) (z : M.obj) :
    (M.mem z (positive T U k) ∨ M.mem z (negative T U k) ↔
      M.mem z (arena c k).nodes ∧ depth (arena c k) z = finish k) ∧
    ¬ (M.mem z (positive T U k) ∧ M.mem z (negative T U k)) := by
  rw [positive_iff,negative_iff]
  constructor
  · constructor
    · rintro (⟨a,_⟩|⟨a,_⟩) <;> exact ⟨a.node,a.1.length⟩
    rintro ⟨v,h⟩
    have a := (arena_iff c k _).mp v
    rw [h] at a
    exact (a.answer (refl _)).elim (fun e => .inr ⟨a,e⟩) (fun e => .inl ⟨a,e⟩)
  rintro ⟨⟨a,e⟩,_,b⟩
  exact exclusive ac (a.state (le_of_lt (later k))).1 b e

def payoff (T : Tree M) (U : M.obj) (k : N M) :=
  Chart.part M (box M M.omega (alphabet T))
    (fun p => Maps M M.omega (alphabet T) p ∧
      (∀ n : N M, M.mem (cut p n) (histories T U k)) ∧
      M.mem (project M (projectionGraph T U k) p) U)

theorem payoff_iff (c : ClosedPayoff T U) (k : N M) (p : M.obj) :
    M.mem p (payoff T U k) ↔ Path (arena c k) p ∧ M.mem (project M (projectionGraph T U k) p) U := by
  let x := V.root M
  have d : D (base M) (fun p => Maps M M.omega (alphabet T) p ∧
      (∀ n : N M, M.mem (cut p n) (histories T U k)) ∧
      M.mem (project M (projectionGraph T U k) p) U) := by
    apply D.and (mapsD (V.const _) (V.const _) x)
    apply D.and
    · apply D.allN
      exact (cutD x.up (Num.norm (V.last _))).mem (V.const _)
    exact (projectD _ x).mem (V.const _)
  rw [payoff,Chart.part_spec d]
  exact ⟨fun ⟨_,v,h,t⟩ => ⟨⟨v,h⟩,t⟩,fun ⟨⟨v,h⟩,t⟩ => ⟨v.bound (fun _ b => b),v,h,t⟩⟩

theorem decide_at (c : ClosedPayoff T U) (v : Path (arena c k) p) :
    (M.mem p (payoff T U k) ↔ M.mem (cut p (finish k)) (positive T U k)) ∧
    (¬ M.mem p (payoff T U k) ↔ M.mem (cut p (finish k)) (negative T U k)) := by
  have a := path_run c v (finish k)
  have t : Agrees (cut p (finish k)) p (finish k) := fun _ w => cut_get _ w
  have b := follows_certificate c v
  rw [← agree_carried t T (refl _)] at b
  have win (e : Yes T U k (cut p (finish k))) := e.2 _ b
  have lose (e : No T U k (cut p (finish k))) :=
    failure_misses (a.state (le_of_lt (later k))).1 e b
  rw [payoff_iff c,and_iff_right v,positive_iff,negative_iff,and_iff_right a,and_iff_right a]
  have d : No T U k (cut p (finish k)) ∨ Yes T U k (cut p (finish k)) := a.answer (refl _)
  exact ⟨⟨fun h => d.resolve_left (fun e => lose e h),win⟩,
    ⟨fun h => d.resolve_right (fun e => h (win e)),lose⟩⟩

theorem determined_by_prefix (c : ClosedPayoff T U) (v : Path (arena c k) p)
    (w : Path (arena c k) z) (e : cut p (finish k) = cut z (finish k)) :
    M.mem p (payoff T U k) ↔ M.mem z (payoff T U k) := by
  rw [(decide_at c v).1,(decide_at c w).1,e]

theorem clopen (c : ClosedPayoff T U) (k : N M) :
    (chart (arena c k)).IsOpen ((chart (arena c k)).test (payoff T U k)) ∧
    ClosedPayoff (arena c k) (payoff T U k) :=
  ⟨fun p h => ⟨finish k,fun q e => (determined_by_prefix c p.2 q.2 e).mp h⟩,
    fun _ t => (paths_iff _ _).mpr ((payoff_iff c _ _).mp t).1,
    fun p h => ⟨finish k,fun q e t => h ((determined_by_prefix c p.2 q.2 e).mpr t)⟩⟩

end IU8111DC.TreeGame.Challenge
