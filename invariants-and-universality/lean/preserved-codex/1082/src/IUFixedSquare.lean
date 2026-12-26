import IUFixedBounded
import IUFinite
import IUOrdinal

/-!
## Operators on the internal square

In a transitive set with the indicated bounded operations, the reals
are its power set of ω.  Likewise the domain of a square operator is
its power set of the real square.  Separation first constructs each
output subset, then the graph over these two internal power sets.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open InvariantsUniversality.JPCube (Cantor)
open IU1082.Square
open scoped Classical

namespace SquareOps

variable {W : ZFSet.{0}} (B : BoundedOps W)

private def squareSet (W : ZFSet.{0}) := prod (reals W) (reals W)
private def sets (W : ZFSet.{0}) := ZFSet.range fun A : Family W => subset A.val

include B in
private theorem real_domain : reals W ∈ W := by
  obtain ⟨S, hS, spec⟩ := B.power _ B.infinity
  suffices S = reals W by rwa [← this]
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    have hm := B.transitive.mem_trans hy hS
    have sub := (spec y hm).mp hy
    let x : Cantor := fun i => decide (nat i ∈ y)
    have eq : real x = y := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
        exact of_decide_eq_true i.property
      · intro hz
        have hn := sub hz
        rw [omega_eq_nat_range] at hn
        obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hn
        exact (mem_real x i).mpr (decide_eq_true hz)
    exact ZFSet.mem_range.mpr ⟨⟨x, eq.symm ▸ hm⟩, eq⟩
  · intro hy
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hy
    refine (spec _ x.property).mpr ?_
    intro y he
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp he
    exact nat_omega n.val

include B in
private theorem square_domain : squareSet W ∈ W :=
  B.toGroundBase.prod (real_domain B) (real_domain B)

private theorem encoded (p : Points W) : encode p ∈ squareSet W :=
  pair_mem_prod.mpr ⟨mem_reals p.1, mem_reals p.2⟩

private theorem decode {e : ZFSet.{0}} (he : e ∈ squareSet W) :
    ∃ p : Points W, encode p = e := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp he
  obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hx
  obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hy
  exact ⟨(a, b), rfl⟩

private theorem subset_bound (A : Points W → Bool) : subset A ⊆ squareSet W := by
  intro e he
  obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp he
  exact encoded p.val

private theorem in_sets (A : Family W) : subset A.val ∈ sets W := ZFSet.mem_range.mpr ⟨A, rfl⟩

include B in
private theorem sets_domain : sets W ∈ W := by
  obtain ⟨S, hS, spec⟩ := B.power _ (square_domain B)
  suffices S = sets W by rwa [← this]
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    have hm := B.transitive.mem_trans hy hS
    have sub := (spec y hm).mp hy
    let A : Points W → Bool := fun p => decide (encode p ∈ y)
    have eq : subset A = y := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp hz
        exact of_decide_eq_true p.property
      · intro hz
        obtain ⟨p, rfl⟩ := decode (sub hz)
        exact (mem_subset p A).mpr (decide_eq_true hz)
    exact ZFSet.mem_range.mpr ⟨⟨A, eq.symm ▸ hm⟩, eq⟩
  · intro hy
    obtain ⟨A, rfl⟩ := ZFSet.mem_range.mp hy
    exact (spec _ A.property).mpr (subset_bound _)

private theorem family_inj {A C : Family W} (e : subset A.val = subset C.val) : A = C := by
  apply Subtype.ext
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [← mem_subset, e, mem_subset]

private theorem graph_iff (g : Family W → Family W) (A C : Family W) :
    pair (subset A.val) (subset C.val) ∈ opGraph g ↔ g A = C := by
  constructor
  · intro h
    obtain ⟨Y, hy⟩ := ZFSet.mem_range.mp h
    obtain ⟨ha, hc⟩ := pair_inj.mp hy
    obtain rfl := family_inj ha
    exact family_inj hc
  · rintro rfl
    exact ZFSet.mem_range.mpr ⟨A, rfl⟩

include B in
private theorem subset_of_test (φ : Formula) (hb : isBounded φ) (v : List ZFSet.{0})
    (hv : ∀ y ∈ v, y ∈ W) (A : Points W → Bool)
    (test : ∀ p, φ.eval W (encode p :: v) ↔ A p = true) :
    subset A ∈ W := by
  have h := B.transfer φ hb v hv (square_domain B) (fun e => e ∈ subset A) (by
    intro e he
    obtain ⟨p, rfl⟩ := decode he
    exact (test p).trans (mem_subset p A).symm)
  have eq : ZFSet.sep (fun e => e ∈ subset A) (squareSet W) = subset A :=
    ZFSet.ext fun e => mem_sep.trans ⟨And.right, fun he => ⟨subset_bound A he, he⟩⟩
  rwa [eq] at h

/-- In the innermost formula the variables in order are the point,
output set, input set, candidate graph entry, family, square, and parameters. -/
private def graphTest (φ : Formula) : Formula :=
  .bex (.var 1) (.bex (.var 2)
    (.conj (.eq (.var 2) (.pair (.var 1) (.var 0)))
      (.ball (.var 4) (.iff (.mem (.var 0) (.var 1)) φ))))

include B in
private theorem operator_of_test (φ : Formula) (hb : isBounded φ) (v : List ZFSet.{0})
    (hv : ∀ y ∈ v, y ∈ W) (F : (Points W → Bool) → Points W → Bool)
    (test : ∀ (A : Family W) (p : Points W) (t u : ZFSet.{0}),
      φ.eval W (encode p :: t :: subset A.val :: u :: sets W :: squareSet W :: v) ↔
        F A.val p = true) : Operator W F := by
  have hY := sets_domain B
  have hD := square_domain B
  have output (A : Family W) : subset (F A.val) ∈ W := by
    refine subset_of_test B φ hb (sets W :: subset A.val :: sets W :: sets W :: squareSet W :: v)
      ?_ _ (fun p => test A p _ _)
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | hy
    · exact hY
    · exact A.property
    · exact hY
    · exact hY
    · exact hD
    · exact hv y hy
  let g : Family W → Family W := fun A => ⟨F A.val, output A⟩
  refine ⟨g, ?_, fun _ => rfl⟩
  have form : isBounded (graphTest φ) := by simp only [graphTest, isBounded, hb, Bool.and_self]
  have params : ∀ y ∈ sets W :: squareSet W :: v, y ∈ W := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hY
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hD
    exact hv y hy
  have h := B.transfer (graphTest φ) form _ params (B.toGroundBase.prod hY hY)
    (fun e => e ∈ opGraph g) (by
      intro e he
      obtain ⟨a, ha, b, hb', rfl⟩ := mem_prod.mp he
      obtain ⟨A, rfl⟩ := ZFSet.mem_range.mp ha
      obtain ⟨C, rfl⟩ := ZFSet.mem_range.mp hb'
      let z := pair (subset A.val) (subset C.val)
      rw [graph_iff]
      change (∃ a ∈ sets W, ∃ b ∈ sets W, z = pair a b ∧
        ∀ e ∈ squareSet W, e ∈ b ↔ φ.eval W (e :: b :: a :: z :: sets W :: squareSet W :: v)) ↔ _
      constructor
      · rintro ⟨a, _, b, _, heq, hs⟩
        obtain ⟨rfl, rfl⟩ := pair_inj.mp heq
        apply Subtype.ext
        funext p
        apply Bool.eq_iff_iff.mpr
        exact (test A p _ z).symm.trans ((hs _ (encoded p)).symm.trans (mem_subset p C.val))
      · rintro rfl
        refine ⟨_, in_sets A, _, in_sets (g A), rfl, ?_⟩
        intro e he
        obtain ⟨p, rfl⟩ := decode he
        exact (mem_subset p (g A).val).trans (test A p _ _).symm)
  have eq : ZFSet.sep (fun e => e ∈ opGraph g) (prod (sets W) (sets W)) = opGraph g := by
    apply ZFSet.ext
    intro e
    refine mem_sep.trans ⟨And.right, fun he => ⟨?_, he⟩⟩
    obtain ⟨A, rfl⟩ := ZFSet.mem_range.mp he
    exact pair_mem_prod.mpr ⟨in_sets A, in_sets (g A)⟩
  rwa [eq] at h

private def lit (b : Bool) : Formula :=
  if b then .eq (.var 0) (.var 0) else .neg (.eq (.var 0) (.var 0))

private theorem lit_eval (W : ZFSet.{0}) (v : List ZFSet.{0}) (b : Bool) :
    (lit b).eval W v ↔ b = true := by
  cases b <;> simp [lit, Formula.eval]

private def branch (a b c : Formula) : Formula :=
  .disj (.conj a b) (.conj (.neg a) c)

private theorem branch_eval {v : List ZFSet.{0}} {f g h : Formula} {a b c : Bool}
    (hf : f.eval W v ↔ a = true) (hg : g.eval W v ↔ b = true) (hh : h.eval W v ↔ c = true) :
    (branch f g h).eval W v ↔ (if a then b else c) = true := by
  change (f.eval W v ∧ g.eval W v ∨ ¬ f.eval W v ∧ h.eval W v) ↔ _
  rw [hf, hg, hh]
  cases a <;> simp

private def table (u : Bool → Bool → Bool) (f g : Formula) : Formula :=
  branch f (branch g (lit (u true true)) (lit (u true false)))
    (branch g (lit (u false true)) (lit (u false false)))

private theorem table_eval (u : Bool → Bool → Bool)
    {v : List ZFSet.{0}} {f g : Formula} {a b : Bool}
    (hf : f.eval W v ↔ a = true) (hg : g.eval W v ↔ b = true) :
    (table u f g).eval W v ↔ u a b = true := by
  have r := branch_eval hf
    (branch_eval hg (lit_eval W v (u true true)) (lit_eval W v (u true false)))
    (branch_eval hg (lit_eval W v (u false true)) (lit_eval W v (u false false)))
  cases a <;> cases b <;> exact r

private def cylinderTest (u : Bool → Bool → Bool) : Formula :=
  .bex (.var 1) (.bex (.var 2)
    (.conj (.eq (.var 2) (.pair (.var 1) (.var 0)))
      (table u (.mem (.var 4) (.var 1)) (.mem (.var 5) (.var 0)))))

private theorem cylinderBounded (u : Bool → Bool → Bool) : isBounded (cylinderTest u) := by
  have h (b : Bool) : isBounded (lit b) := by cases b <;> decide
  simp only [cylinderTest, table, branch, isBounded, h, Bool.and_self]

private def inverseTest : Formula :=
  .bex (.var 6) (.bex (.var 7) (.bex (.var 8) (.bex (.var 9)
    (.conj (.eq (.var 4) (.pair (.var 3) (.var 2)))
      (.conj (.mem (.pair (.var 3) (.var 1)) (.var 11))
        (.conj (.mem (.pair (.var 2) (.var 0)) (.var 11))
          (.mem (.pair (.var 1) (.var 0)) (.var 6))))))))

private theorem restricted_value (f : Cantor → Cantor) (x : X W) {z : ZFSet.{0}}
    (hz : pair (real x.val) z ∈ restricted W f) : z = real (f x.val) := by
  obtain ⟨y, hy⟩ := ZFSet.mem_range.mp hz
  obtain ⟨h₁, h₂⟩ := pair_inj.mp hy
  have eq : y = x := Subtype.ext (real_injective h₁)
  subst y
  exact h₂.symm

private def query (i : ℕ) : Formula :=
  .bex (.var 4) (.conj (.mem (.pair (.var 3) (.var 0)) (.var (i+1)))
    (.mem (.var 1) (.var 0)))

private theorem query_iff (g : Family W → Family W) (A : Family W) (p : Points W) :
    (∃ Y ∈ sets W, pair (subset A.val) Y ∈ opGraph g ∧ encode p ∈ Y) ↔
      (g A).val p = true := by
  constructor
  · rintro ⟨Y, hY, he, hp⟩
    obtain ⟨C, rfl⟩ := ZFSet.mem_range.mp hY
    obtain rfl := (graph_iff g A C).mp he
    exact (mem_subset p _).mp hp
  · intro hp
    exact ⟨_, in_sets (g A), (graph_iff g A _).mpr rfl, (mem_subset p _).mpr hp⟩

end SquareOps

open SquareOps

variable {W : ZFSet.{0}} (B : BoundedOps W)
include B

theorem cylinder_of_bounded (i j : ℕ) (v : Bool → Bool → Bool) :
    subset (fun p : Points W => v (p.1.val i) (p.2.val j)) ∈ W := by
  refine subset_of_test B (cylinderTest v) (cylinderBounded v) [reals W, nat i, nat j] ?_ _ ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact real_domain B
    · exact B.transitive.mem_trans (nat_omega i) B.infinity
    · exact B.transitive.mem_trans (nat_omega j) B.infinity
  · intro p
    let f : Formula := .mem (.var 4) (.var 1)
    let g : Formula := .mem (.var 5) (.var 0)
    let l := [encode p, reals W, nat i, nat j]
    change (∃ x ∈ reals W, ∃ y ∈ reals W, encode p = pair x y ∧
      (table v f g).eval W (y :: x :: l)) ↔ _
    have spec : (table v f g).eval W (real p.2.val :: real p.1.val :: l) ↔
        v (p.1.val i) (p.2.val j) = true :=
      table_eval v (mem_real p.1.val i) (mem_real p.2.val j)
    constructor
    · rintro ⟨x, _, y, _, he, h⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp he
      exact spec.mp h
    · exact fun h => ⟨_, mem_reals p.1, _, mem_reals p.2, rfl, spec.mpr h⟩

theorem inverseImage_of_bounded {f : Cantor → Cantor} (h : Internal W f) :
    Operator W (fun A => A ∘ lift h) := by
  refine operator_of_test B inverseTest (by decide) [reals W, restricted W f] ?_ _ ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact real_domain B
    · exact h.2
  · intro A p t z
    change (∃ x ∈ reals W, ∃ y ∈ reals W, ∃ u ∈ reals W, ∃ v ∈ reals W,
      encode p = pair x y ∧ pair x u ∈ restricted W f ∧ pair y v ∈ restricted W f ∧
      pair u v ∈ subset A.val) ↔ A.val (lift h p) = true
    constructor
    · rintro ⟨x, _, y, _, u, _, v, _, he, hu, hv, hp⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp he
      rw [restricted_value f p.1 hu, restricted_value f p.2 hv] at hp
      exact (mem_subset (lift h p) _).mp hp
    · intro hp
      exact ⟨_, mem_reals p.1, _, mem_reals p.2, _, mem_reals (lift h p).1,
        _, mem_reals (lift h p).2, rfl, ZFSet.mem_range.mpr ⟨p.1, rfl⟩,
        ZFSet.mem_range.mpr ⟨p.2, rfl⟩, (mem_subset (lift h p) _).mpr hp⟩

theorem constant_of_bounded (b : Bool) : Operator W (fun _ _ => b) :=
  operator_of_test B (lit b) (by cases b <;> decide) [] (by simp) _ (fun _ _ _ _ => lit_eval W _ b)

theorem choose_of_bounded {F G H : (Points W → Bool) → Points W → Bool}
    (hF : Operator W F) (hG : Operator W G) (hH : Operator W H) :
    Operator W (fun A p => if F A p then G A p else H A p) := by
  obtain ⟨f, hf, ef⟩ := hF
  obtain ⟨g, hg, eg⟩ := hG
  obtain ⟨h, hh, eh⟩ := hH
  refine operator_of_test B (branch (query 6) (query 7) (query 8)) (by decide)
    [opGraph f, opGraph g, opGraph h] ?_ _ ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hf
    · exact hg
    · exact hh
  · intro A p t z
    apply branch_eval
    · rw [← ef A]
      exact query_iff f A p
    · rw [← eg A]
      exact query_iff g A p
    · rw [← eh A]
      exact query_iff h A p

end IU1082.Conventional
