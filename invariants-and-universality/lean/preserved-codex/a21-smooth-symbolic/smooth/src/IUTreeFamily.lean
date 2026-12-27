import IUPrewords

/-! The smooth geometric component only. No claim of symbolic isomorphism,
weak mixing, or complexity is made by these declarations. -/
noncomputable section
open Function Filter Topology MeasureTheory
open scoped ContDiff
namespace ToralAbC

/-- Trees on the naturals with nodes at every depth, in the inherited product topology. -/
abbrev Trees := {T : List ℕ → Bool //
  (∀ u v, T (u ++ v) = true → T u = true) ∧ ∀ n, ∃ u, u.length = n ∧ T u = true}

abbrev Bits := fun _ : ℕ => Bool
def node (n : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) n).getD []
def bits (T : Trees) : Codes Bits := fun n => T.val (node n)

theorem bits_continuous : Continuous bits :=
  continuous_pi fun n => (continuous_apply (node n)).comp continuous_subtype_val

theorem bits_injective : Injective bits := by
  intro T S h
  apply Subtype.ext
  funext u
  simpa [bits,node,Encodable.encodek] using congrFun h (Encodable.encode u)

namespace Book

variable {A : ℕ → Type} [∀ i, Finite (A i)] (B : Book A) (e : Tolerances)

def path := B.program.recipe e

/-- The actual untwisted permutation reads the requested letters after the twist.
Both clauses use the very same selected stage map and its input data. -/
theorem kernels (n : ℕ) (w : Word A (n+1)) :
    let D := B.entry e n
    D.instruction.Implements e w (((B.path e).step e n).h w) ∧
    ∀ z, rowLabel (s := (B.program.phase e n).s.val) (d := D.ratio.val)
      (D.instruction.perm w z) = D.letters w z :=
  ⟨B.program.step_exact e n w,(B.entry e n).reads w⟩

theorem smooth_twisted_family [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)] :
    let R := B.path e
    Continuous (R.limit e) ∧
    Summable (fun n => 1 / ((R.ell e n).val : ℝ)) ∧
    (∀ n, (R.step e n).lower ≤ (R.ell e n).val ∧
      (R.step e n).divisor.val ∣ (R.ell e n).val ∧
      (R.phase e (n+1)).a.val = (R.phase e n).a.val +
        1 / (((R.step e n).k.val:ℝ) * (R.ell e n).val * (R.phase e n).a.q ^ 2)) ∧
    (∀ x n, Both (e.K n) (e.ε n / 16) (R.T e x n) (R.T e x (n+1)) ∧
      gap (R.T e x n) (R.T e x (n+1)) < e.ε n / 4 ∧
      Both (e.K n) (tail e.d n) (R.T e x n) (R.limit e x)) ∧
    (∀ x, TendstoUniformly (fun n => (R.T e x n).up) (R.limit e x).up atTop ∧
      TendstoUniformly (fun n => (R.T e x n).rev) (R.limit e x).rev atTop) ∧
    (∀ x y n, cut x n = cut y n →
      R.T e x n = R.T e y n ∧ gap (R.limit e x) (R.limit e y) < e.ε n) := by
  let R := B.path e
  exact ⟨R.continuous_limit e,R.summable_reciprocals e,
    fun n => ⟨(R.parameters e n).1,(R.parameters e n).2.1,R.rational_update e n⟩,
    fun x n => ⟨R.increments e x n,R.step_gap e x n,R.tails e x n⟩,
    fun x => (R.converges e x).choose_spec.2,
    fun _ _ _ h => ⟨R.stage_agreement e h,R.prefix_gap e h⟩⟩

end Book

def family (B : Book Bits) (e : Tolerances) (T : Trees) :=
  (B.path e).limit e (bits T)

/-- A smooth tree-indexed family for any balanced finite preword rule.
This single endpoint includes the actual geometric stage prescription,
the uniform all-order bounds on both lifts, and the finite-prefix estimate. -/
theorem smooth_tree_family (B : Book Bits) (e : Tolerances) :
    let R := B.path e
    let F := family B e
    Continuous F ∧
    (∀ n w, let D := B.entry e n
      D.instruction.Implements e w ((R.step e n).h w) ∧
      ∀ z, rowLabel (s := (B.program.phase e n).s.val) (d := D.ratio.val)
        (D.instruction.perm w z) = D.letters w z) ∧
    Summable e.d ∧ Summable (fun n => 1 / ((R.ell e n).val : ℝ)) ∧
    (∀ n, (R.step e n).lower ≤ (R.ell e n).val ∧
      (R.step e n).divisor.val ∣ (R.ell e n).val ∧
      (R.phase e (n+1)).a.val = (R.phase e n).a.val +
        1 / (((R.step e n).k.val:ℝ) * (R.ell e n).val * (R.phase e n).a.q ^ 2)) ∧
    (∀ T n, Both (e.K n) (e.ε n / 16) (R.T e (bits T) n) (R.T e (bits T) (n+1)) ∧
      gap (R.T e (bits T) n) (R.T e (bits T) (n+1)) < e.ε n / 4 ∧
      Both (e.K n) (tail e.d n) (R.T e (bits T) n) (F T)) ∧
    (∀ T, TendstoUniformly (fun n => (R.T e (bits T) n).up) (F T).up atTop ∧
      TendstoUniformly (fun n => (R.T e (bits T) n).rev) (F T).rev atTop ∧
      ContDiff ℝ ∞ (F T).up ∧ ContDiff ℝ ∞ (F T).rev ∧
      LeftInverse (F T).rev (F T).up ∧ LeftInverse (F T).up (F T).rev ∧
      MeasurePreserving (F T).torus area area ∧
      MeasurePreserving (F T).torus.symm area area) ∧
    (∀ T S : Trees, ∀ n, (∀ i < n, T.val (node i) = S.val (node i)) →
      R.T e (bits T) n = R.T e (bits S) n ∧
      Both (e.K n) (tail e.d n + tail e.d n) (F T) (F S) ∧ gap (F T) (F S) < e.ε n) := by
  obtain ⟨hc,hl,hn,hd,ht,hp⟩ := B.smooth_twisted_family e
  refine ⟨hc.comp bits_continuous,B.kernels e,e.dsummable,hl,hn,fun T => hd (bits T),?_,?_⟩
  · intro T
    let f := family B e T
    exact ⟨(ht (bits T)).1,(ht (bits T)).2,f.smooth,f.rsmooth,f.left,f.right,f.law,f.rlaw⟩
  · intro T S n h
    have he : cut (bits T) n = cut (bits S) n := funext fun i => h i.val i.isLt
    exact ⟨(hp _ _ n he).1,(B.path e).prefix_estimate e he,(hp _ _ n he).2⟩

end ToralAbC
