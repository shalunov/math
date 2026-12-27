import H8111Quasi

/-! Closed payoffs in the prefix topology on internal paths and the set of all legal cylinders missing the payoff. -/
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


def chart (T : Tree M) : Chart M where
  X := {p : M.obj // Path T p}
  addr := Subtype.val
  box := paths T
  bound := fun p => (paths_iff _ _).mpr p.2
  near := fun p q n => cut p.val n = cut q.val n

def ClosedPayoff (T : Tree M) (U : M.obj) :=
  M.sub U (paths T) ∧ (chart T).IsOpen (fun p => ¬ (chart T).test U p)

def Miss (T : Tree M) (U f : M.obj) :=
  ∀ p, Path T p → cut p (depth T f) = f → ¬ M.mem p U

theorem missD (T : Tree M) (U : M.obj) (v : V C a) :
    D C (fun t => Miss T U (a t)) := by
  let p := V.last C
  apply D.all
  exact (pathD T p).imp (((cutD p (depthD T v.up)).eq v.up).imp (p.mem (V.const U)).neg)

def missing (T : Tree M) (U : M.obj) := Chart.part M T.nodes (Miss T U)

theorem missing_iff (T : Tree M) (U f : M.obj) :
    M.mem f (missing T U) ↔ M.mem f T.nodes ∧ Miss T U f :=
  Chart.part_spec (missD T U (V.root M)) f

theorem cut_shorter (a : Path T p) (b : Path T z) (t : cut p m = cut z m) (w : n ≤ m) :
    cut p n = cut z n := by
  rw [← a.1.cut_cut (down m) w,t,b.1.cut_cut (down m) w]

theorem long_miss (c : ClosedPayoff T U) (v : Path T p) (u : ¬ M.mem p U) (n : N M) :
    ∃ m, n ≤ m ∧ Miss T U (cut p m) := by
  obtain ⟨l,a⟩ := c.2 ⟨p,v⟩ u
  have b : ∃ m, n ≤ m ∧ l ≤ m :=
    (total n l).elim (fun h => ⟨l,h,refl _⟩) (fun h => ⟨n,refl _,le_of_lt h⟩)
  obtain ⟨m,d,e⟩ := b
  refine ⟨m,d,fun z w h => ?_⟩
  rw [v.depth_eq] at h
  exact a ⟨z,w⟩ (cut_shorter v w h.symm e)

theorem complement_code (c : ClosedPayoff T U) (v : Path T p) :
    ¬ M.mem p U ↔ ∃ n, M.mem (cut p n) (missing T U) := by
  constructor
  · intro t
    obtain ⟨m,_,h⟩ := long_miss c v t 0
    exact ⟨m,(missing_iff _ _ _).mpr ⟨v.2 m,h⟩⟩
  rintro ⟨m,w⟩
  exact ((missing_iff _ _ _).mp w).2 _ v (by rw [v.depth_eq])

def Success (T : Tree M) (U R f Q : M.obj) :=
  Second T f R Q ∧ ∀ p, Body T Q p → M.mem p U

def Failure (T : Tree M) (U R f Q : M.obj) :=
  ∃ g, M.mem g R ∧ Below T f g ∧ Miss T U g ∧ Q = residual T T.nodes g

def Answer (T : Tree M) (U R f Q : M.obj) :=
  Failure T U R f Q ∨ Success T U R f Q

theorem successD (T : Tree M) (U : M.obj) (w : V C a) (v : V C b) (u : V C c) :
    D C (fun t => Success T U (a t) (b t) (c t)) := by
  apply D.and (secondD T v w u)
  apply D.all
  exact (bodyD T u.up (V.last C)).imp ((V.last C).mem (V.const U))

theorem failureD (T : Tree M) (U : M.obj) (w : V C a) (v : V C b) (u : V C c) :
    D C (fun t => Failure T U (a t) (b t) (c t)) := by
  let e := V.last C
  apply D.ex
  exact (e.mem w.up).and ((belowD T v.up e).and
    ((missD T U e).and (u.up.eq (resD T (V.const _) e))))

theorem answerD (T : Tree M) (U : M.obj) (w : V C a) (v : V C b) (u : V C c) :
    D C (fun t => Answer T U (a t) (b t) (c t)) :=
  (failureD T U w v u).or (successD T U w v u)

theorem failure_of_bad (c : ClosedPayoff T U) (v : Body T (residual T R f) p)
    (a : M.mem f T.nodes) (b : ¬ M.mem p U) :
    ∃ Q, Failure T U R f Q := by
  obtain ⟨e,l⟩ := (body_res a _ _).mp v
  obtain ⟨m,t,h⟩ := long_miss c e.1 b (depth T f)
  have d := path_order e.1 t
  rw [l] at d
  exact ⟨_,cut p m,e.2 m,d,h,rfl⟩

theorem answer_exists (c : ClosedPayoff T U) (r : Pruned T R) (v : M.mem f R) :
    ∃ Q, Answer T U R f Q := by
  by_cases b : ∃ p, Body T (residual T R f) p ∧ ¬ M.mem p U
  · obtain ⟨p,h,u⟩ := b
    obtain ⟨Q,e⟩ := failure_of_bad c h (r.sub _ v) u
    exact ⟨Q,.inl e⟩
  exact ⟨_,.inr ⟨full_second r v,fun p h => not_not.mp (fun t => b ⟨p,h,t⟩)⟩⟩

end IU8111DC.TreeGame.Challenge
