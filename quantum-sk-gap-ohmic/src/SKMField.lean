module
public import SKMJoin

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}

abbrev BTable := ℕ → ℝ → ℝ
def niceCell (M : BTable) := ∀ j, Tame (M j)

def field (r : ℕ → ℝ) (g : Wind n l → ℝ) (a : Code n l) :=
  ∑ j : Fin l, r j * g (j,a j.castSucc)

def plug (r : ℕ → ℝ) (M : BTable) (g : Wind n l → ℝ) (a : Code n l) (u : ℕ) :=
  M u (field r g a)

def bundle (c : Fin m → Code n l) (r : ℕ → ℝ) (M : BTable) :=
  ∫ g, blocks c (plug r M g) ∂white (Wind n l)

def tagged (c : Fin m → Code n l) (r : ℕ → ℝ) (M A : BTable) (i : Fin m) :=
  ∫ g, pinBlock c (plug r M g) (plug r A g) i ∂white (Wind n l)

theorem prod_cap {P I : Type} [MeasurableSpace P] {f : I → ℝ → P → ℝ}
    (S : Finset I) (h : ∀ i, LocalCap (f i)) :
    LocalCap (fun t p => ∏ i ∈ S, f i t p) := by
  induction S using Finset.induction_on with
  | empty => simp;exact fixed_window (tame_const _)
  | @insert i S b ih =>
    simp only [prod_insert b]
    exact window_mul (h _) ih

theorem prod_tame {P I : Type} [MeasurableSpace P] {f : I → P → ℝ}
    (S : Finset I) (h : ∀ i, Tame (f i)) : Tame (fun p => ∏ i ∈ S, f i p) :=
  local_tame (prod_cap (f:=fun i _ => f i) S (fun i => fixed_window (h i))) 0

theorem field_meas (r : ℕ → ℝ) (a : Code n l) :
    Measurable (fun g => field r g a) := by unfold field;fun_prop

theorem tag_tame {M A : BTable} (u : niceCell M) (v : niceCell A) (r : ℕ → ℝ)
    (c : Fin m → Code n l) (i : Fin m) :
    Tame (fun g => pinBlock c (plug r M g) (plug r A g) i) := by
  unfold pinBlock blocks
  refine prod_tame _ fun a => ?_
  dsimp only
  split_ifs
  · exact pair_tame (v _) (field_meas ..)
  exact pair_tame (u _) (field_meas ..)

theorem tag_stretch {M A : BTable} (u : niceCell M) (v : niceCell A) (r : ℕ → ℝ)
    {c : Pattern m l} {b : Fin m → Code n l} (e : Equiv.Perm (Fin m))
    {f : Stretch m n l} (hf : ∀ j, Function.Injective (f j))
    (h : ∀ i, b (e i) = stretchKey f (c i)) (i : Fin m) :
    tagged c r M A i = tagged b r M A (e i) := by
  have w := stretch_inj hf
  unfold tagged
  rw [← sampled_integral (white_crop w.2) (tag_tame u v r c i).1]
  apply integral_congr_ae
  filter_upwards with g
  apply pin_rekey e w.1 h <;> intro a <;> rfl

theorem tag_exchange (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (k l : ℕ)
    {M A : BTable} (u : niceCell M) (b : niceCell A) (r : ℕ → ℝ) (i j : Fin m) :
    mixKeys ρ k (fun c : Pattern m l => tagged c r M A i) =
    mixKeys ρ k (fun c : Pattern m l => tagged c r M A j) := by
  let e := Equiv.swap i j
  rw [← mix_reindex s _ _ e.injective]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  obtain ⟨f,a,h⟩ := stretch_exists hg hb s hx e.injective k l
  simpa only [e,Equiv.swap_apply_left,keys] using tag_stretch u b r e a h i

-- REPORTS
end SK
end
end
#check SK.prod_cap
#print axioms SK.prod_cap
#check SK.prod_tame
#print axioms SK.prod_tame
#check SK.field_meas
#print axioms SK.field_meas
#check SK.tag_tame
#print axioms SK.tag_tame
#check SK.tag_stretch
#print axioms SK.tag_stretch
#check SK.tag_exchange
#print axioms SK.tag_exchange
