import IUBadForestTree

/-! Games rooted at a binary sequence x. At depth n+1 Alice supplies
level choices for all words starting in branch i. Bob supplies them for
the other branches. Each finite table is encoded by a single natural. -/
namespace IUA11.Shift
open Set Game
open scoped Classical
noncomputable section

abbrev Table := Σ n : ℕ, (Fin n → I) → ℕ
def table := (exists_surjective_nat Table).choose
theorem table_surj : Function.Surjective table := (exists_surjective_nat Table).choose_spec

def lookup (t : Table) (w : Word) : ℕ :=
  if h : t.1 = w.length then t.2 (fun j => w[j.val]'(h ▸ j.isLt)) else 0

def valMove (m : ℕ) := lookup (table m)

def pack (n : ℕ) (a : Word → ℕ) : ℕ :=
  (table_surj ⟨n,fun u => a (List.ofFn u)⟩).choose

theorem valMove_pack {n : ℕ} (a : Word → ℕ) (w : Word) (h : w.length = n) :
    valMove (pack n a) w = a w := by
  subst n
  unfold valMove pack
  rw [(table_surj _).choose_spec]
  change dite (w.length = w.length) _ _ = _
  rw [dite_eq_left rfl]
  exact congrArg a (List.ofFn_get w)

def input (i : I) (z : Play) : Word → ℕ
  | [] => 0
  | j :: w => valMove (z (if j = i then 2*w.length else 2*w.length+1)) (j :: w)

theorem input_meas (i : I) (w : Word) : Measurable (fun z => input i z w) := by
  cases w with
  | nil => exact measurable_const
  | cons j w =>
    exact (measurable_of_countable (fun m => valMove m (j :: w))).comp
      (measurable_pi_apply (if j = i then 2*w.length else 2*w.length+1))

theorem paint_meas (i : I) (w : Word) :
    Measurable (fun p : X × Play => paint p.1 (input i p.2) w) := by
  induction w with
  | nil => exact measurable_fst
  | cons j w ih =>
    simp only [paint_cons]
    have h := (step_meas j).comp
      (ih.prodMk ((input_meas i (j :: w).reverse).comp measurable_snd))
    simpa only [Function.comp_def] using h

def payoff (c : Vertex → I) (i : I) : Set (X × Play) :=
  (fun p => raw p.1 (input i p.2)) ⁻¹' (Subtype.val '' {f | c f ≠ i})

theorem measurable_payoff {c : Vertex → I} (mc : Measurable c) (i : I) :
    MeasurableSet (payoff c i) := by
  have hm : MeasurableSet {f | c f ≠ i} := (measurableSet_eq_fun mc measurable_const).compl
  exact ((MeasurableEmbedding.subtype_coe ok_meas).measurableSet_image' hm).preimage
    (Measurable.of_eval fun w => paint_meas i (reduce w))

theorem payoff_iff {x : X} (h : Rich x) (c : Vertex → I) (i : I) (z : Play) :
    (x,z) ∈ payoff c i ↔ c (build h (input i z)) ≠ i := by
  constructor
  · rintro ⟨f,hf,e⟩
    have he : f = build h (input i z) := Subtype.ext e
    exact he ▸ (show c f ≠ i from hf)
  exact fun hc => ⟨_,hc,rfl⟩

end
end IUA11.Shift
