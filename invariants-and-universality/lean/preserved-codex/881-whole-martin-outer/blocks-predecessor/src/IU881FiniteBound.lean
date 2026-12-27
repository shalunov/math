import IU881FiniteMoves
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable {u v : N M}

def inUnit (M : Model.{u}) (X : M.obj) :=
  M.mem X (NumberCuts M) ∧ M.sub X (CutOne M)

def stepCost (M : Model.{u}) (E : M.obj) : Nat → M.obj
  | 0 => M.empty
  | n+1 => twiceCut M (CutAdd M E (stepCost M E n))

theorem cost_cut (p : M.mem E (NumberCuts M)) (n : Nat) : M.mem (stepCost M E n) (NumberCuts M) := by
  induction n with
  | zero => exact numerical_zero M
  | succ _ h => exact cutAdd_mem (cutAdd_mem p h) (cutAdd_mem p h)

theorem cost_linear (p : M.mem E (NumberCuts M)) (n : Nat) :
    stepCost M E n = CutMul M E (stepCost M (CutOne M) n) := by
  induction n with
  | zero => exact (cut_mul_zero p).symm
  | succ n ih =>
    have g := cost_cut (cutOne_mem M) n
    have a := cutAdd_mem (cutOne_mem M) g
    rw [stepCost,stepCost,twiceCut,twiceCut,cut_left_distrib p a a,cut_left_distrib p (cutOne_mem M) g,
      cut_mul_one p,ih]

theorem same_zero (u : inUnit M X) : squareChange M X X = M.empty := by
  have z : separationCut M X X = M.empty := by
    apply cancel_sum_equality (separation_cut _ _) (numerical_zero M) u.1 (subNil _) u.2
    rw [separation_formula u.1 u.1 u.2 (subId _),cutAdd_comm (numerical_zero M) u.1,cut_add_zero u.1]
  rw [squareChange,z,squareCut,cut_mul_zero (numerical_zero M)]

theorem twice_mono (p : M.mem X (NumberCuts M)) (q : M.mem Y (NumberCuts M)) (v : M.sub X Y) :
    M.sub (twiceCut M X) (twiceCut M Y) := cut_add_mono p p q q v v

theorem two_edges (p : inUnit M X) (q : inUnit M Y) (g : inUnit M Z)
    (a : M.mem L (NumberCuts M)) (b : M.mem R (NumberCuts M))
    (h : M.sub (squareChange M Z X) L) (t : M.sub (squareChange M Z Y) R) :
    M.sub (squareChange M X Y) (twiceCut M (CutAdd M L R)) := by
  have e : M.mem (squareChange M Z X) (NumberCuts M) := square_mem (separation_cut _ _)
  have f : M.mem (squareChange M Z Y) (NumberCuts M) := square_mem (separation_cut _ _)
  exact subChain (squared_triangle p.1 q.1 g.1 p.2 q.2 g.2)
    (twice_mono (cutAdd_mem e f) (cutAdd_mem a b) (cut_add_mono e f a b h t))

theorem route_bound {P : N M → Prop} {S : N M → N M → Prop} {F : N M → M.obj}
    (e : M.mem E (NumberCuts M)) (p : ∀ a, P a → inUnit M (F a))
    (g : ∀ a b, P a → P b → S a b → M.sub (squareChange M (F b) (F a)) E)
    (h : P u) (k : P v) (r : route P S m u v) :
    M.sub (squareChange M (F u) (F v)) (stepCost M E m) := by
  induction m generalizing u with
  | zero =>
    rw [show u = v from r,same_zero (p _ k)]
    exact subNil _
  | succ n ih =>
    obtain ⟨a,y,t,z⟩ := r
    exact two_edges (p u h) (p v k) (p a y) e (cost_cut e n) (g _ _ h y t) (ih y z)

def finiteConstant (M : Model.{u}) (b m : Nat) :=
  twiceCut M (CutAdd M (stepCost M (CutOne M) b) (stepCost M (CutOne M) (m+1)))

theorem finite_constant_cut (M : Model.{u}) (b m : Nat) :
    M.mem (finiteConstant M b m) (NumberCuts M) := by
  have p := cutAdd_mem (cost_cut (cutOne_mem M) b) (cost_cut (cutOne_mem M) (m+1))
  exact cutAdd_mem p p

/-- Quantitative oscillation on the full finite factor. Any common
squared edge bound E gives the displayed bound between any two points
of the prefix and nonzero-tag product. -/
theorem finite_factor_bound {b m : Nat} (e : M.mem E (NumberCuts M))
    (f : N M → N M → M.obj)
    (p : ∀ a u, Level (width M b) a → star (width M m) u → inUnit M (f a u))
    (pref : ∀ a c u, Level (width M b) a → Level (width M b) c → star (width M m) u →
      prefixStep (width M b) a c → M.sub (squareChange M (f c u) (f a u)) E)
    (tag : ∀ a u v, Level (width M b) a → star (width M m) u → star (width M m) v →
      tagStep (width M m) u v → M.sub (squareChange M (f a v) (f a u)) E)
    (h : Level (width M b) a) (g : Level (width M b) c)
    (s : star (width M m) u) (t : star (width M m) v) :
    M.sub (squareChange M (f a u) (f c v)) (CutMul M E (finiteConstant M b m)) := by
  have i := route_bound (F:=fun z => f z u) e (fun _ y => p _ _ y s)
    (fun _ _ y z => pref _ _ _ y z s) g h (prefix_route g h)
  have j := route_bound (F:=f c) e (fun _ y => p _ _ g y)
    (fun _ _ => tag _ _ _ g) s t (tag_route s t)
  have w := two_edges (p a u h s) (p c v g t) (p c u g s) (cost_cut e b) (cost_cut e (m+1)) i j
  have d₁ := cost_cut (cutOne_mem M) b
  have d₂ := cost_cut (cutOne_mem M) (m+1)
  have y := cutAdd_mem d₁ d₂
  rw [finiteConstant,twiceCut,cut_left_distrib e y y,cut_left_distrib e d₁ d₂,← cost_linear e,
    ← cost_linear e]
  exact w

end IU881.Freeze.Block
