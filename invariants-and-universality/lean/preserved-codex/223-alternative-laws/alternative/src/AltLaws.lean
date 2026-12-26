import AltPair

/-! Model laws are coded on the whole internal power set, not on a
countable external enumeration of events. Their countable additivity
only concerns sequences coded in the model. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


def prefixEvent (Z : TransitiveZF M) (k t : ℕ) : Event Z :=
  event (p:=fun x => prefixId x.val k = t)
    ((prefix_num (x:=id) (V.self (Re Z)) (Num.const _)).eq (Num.const _))

def degreeEvent (Z : TransitiveZF M) {b : U} (hb : b ∈ M) : Event Z :=
  event ((V.degree (x:=id) (V.self (Re Z))).mem (V.const hb))

/-- The numerical graph is coded by the lower rational cuts of the
values on all model subsets of the real space. -/
structure Laws (K : ListIndex Z J) where
  prob : J → Event Z → ℝ≥0∞
  graph : D (((K.box.prod (events Z)).prod (N Z)).prod (N Z))
    (fun v => (v.1.2 : ℝ≥0∞) / ((v.2 : ℝ≥0∞) + 1) < prob v.1.1.1 v.1.1.2)
  total : ∀ j, prob j (event (all_coded Z)) = 1
  empty : ∀ j b, (∀ x, ¬ survives b x) → prob j b = 0
  congr : ∀ j b c, (∀ x, survives b x ↔ survives c x) → prob j b = prob j c
  series : ∀ j {p : ℕ → R M → Prop} (d : Pred (N Z) p),
    (∀ i k x, p i x → p k x → i = k) →
    prob j (event (accepted d)) = ∑' n, prob j (dropAt d n)

def realizes (μ : Laws K) (f : Raw K) :=
  ∀ j b, mass (fun x => survives b (f.get j x)) = μ.prob j b

/-- Generic simultaneous sampling of a model-coded collection of real
probability laws. This input is needed for existence, not comparison of
given samples. -/
def Sampling (Z : TransitiveZF M) :=
  ∀ {J : Type} {K : ListIndex Z J} (μ : Laws K), ∃ w : Raw K, realizes μ w

def Lift (a : Base L) (F : Family L K) (μ : Laws K) :=
  ∀ j b (hb : b ∈ M), μ.prob j (degreeEvent Z hb) = mass (fun x => out a F j x ∈ b)

def ProductOf (μ : Laws K) (w : Raw K) :=
  realizes μ w ∧ ∀ (s : Finset J) (k t : J → ℕ), rate w (cell s k t) =
    ∏ j ∈ s, μ.prob j (prefixEvent Z (k j) (t j))

variable {a : Base L} {F : Family L K} {μ ν : Laws K} {f g : Raw K}

theorem rates_of_realization (h : realizes μ f) (j : J) {p : R M → Prop}
    (d : D (Re Z) p) : mass (fun x => p (f.get j x)) = μ.prob j (event d) :=
  (mass_ext fun _ => (codeSet_spec _).symm).trans (h j (event d))

theorem valid_of_lift (h : Lift a F μ) (m : realizes μ f) : Valid a F f := by
  intro j b hb
  exact (rates_of_realization m j ((V.degree (x:=id) (V.self (Re Z))).mem (V.const hb))).trans
    (h j b hb)

theorem canonical_product (P : ProductInput Z) (m : realizes μ f) :
    ProductOf μ (independent f) := by
  constructor
  · intro j b
    exact (P.rows (K.slot j + 1) _ (vtest (f:=f.get j) (f.slice j) (event_coded b))).trans (m j b)
  · intro s k t
    rw [P.rectangles]
    exact Finset.prod_congr rfl fun j _ =>
      rates_of_realization m j ((prefix_num (x:=id) (V.self (Re Z)) (Num.const _)).eq (Num.const _))

theorem product_projection (T : Splitting Z) (P : ProductInput Z) (h : ProductOf μ f)
    {p : (J → R M) → Prop} (dp : Test K p) :
    rate f p = rate (independent f) p := by
  rw [P.regular _ p dp,P.regular (independent f) p dp]
  apply iInf_congr
  intro c
  rw [open_rate T,open_rate T]
  apply tsum_congr
  intro n
  rcases c.shape n with z|⟨s,k,t,u⟩
  · exact mass_ext fun _ => iff_of_false (z _) (z _)
  · rw [show c.cells n = cell s k t from funext fun _ => propext (u _),h.2,P.rectangles]
    exact Finset.prod_congr rfl fun j _ =>
      (rates_of_realization h.1 j ((prefix_num (x:=id) (V.self (Re Z)) (Num.const _)).eq
        (Num.const _))).symm

theorem product_of_lifts (T : Splitting Z) (B : BorelAccuracy Z) (P : ProductInput Z)
    (h : Lift a F μ) (k : Lift a F ν) (hf : ProductOf μ f) (hg : ProductOf ν g) :
    ∃ l r : Raw K, (∀ p, Test K p → rate l p = rate f p) ∧
      (∀ p, Test K p → rate r p = rate g p) ∧
      ∀ x j, deg M (l.get j x).val = deg M (r.get j x).val := by
  obtain ⟨l,r,hl,hr,u⟩ := joint_coupling T B P
    (valid_margins (valid_of_lift h hf.1) (valid_of_lift k hg.1))
  exact ⟨l,r,fun _ d => (hl _ d).trans (product_projection T P hf d).symm,
    fun _ d => (hr _ d).trans (product_projection T P hg d).symm,u⟩

theorem different_laws (T : Splitting Z) (B : BorelAccuracy Z) (P : ProductInput Z)
    (h : Lift a F μ) (k : Lift a F ν) (hf : ProductOf μ f) (hg : ProductOf ν g)
    (b : U) (hb : b ∈ M) :
    rate f (quotient K b) = rate g (quotient K b) := by
  obtain ⟨l,r,hl,hr,u⟩ := product_of_lifts T B P h k hf hg
  refine (hl _ (quotient_test hb)).symm.trans ((mass_ext ?_).trans (hr _ (quotient_test hb)))
  intro x
  exact iff_of_eq (congrArg (fun z => vec K z ∈ b) (funext (u x)))

end IU223.Alt
