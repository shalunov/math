import WordEvaluation1796

/-! Evaluation of real arithmetic in one filter. Use a cut on the
rationals even for generic exponents. A malformed cut is detected. -/
noncomputable section
namespace IU1796.Selector
open Filter IU1794.Extension FixedCardinal.SectionHost
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}}

abbrev Cut := ℚ → C.{u}
def Tracks (G : Generic M C.{u}) (a : Cut.{u}) (x : ℝ) := ∀ q : ℚ, G.holds (a q) ↔ (q : ℝ) < x
def proper (a : Cut.{u}) : C.{u} :=
  (⨆ q, a q) ⊓ (⨆ q, (a q)ᶜ) ⊓
  (⨅ q, ⨅ r, Ground (q < r) C ⇨ (a r ⇨ a q)) ⊓
  (⨅ q, a q ⇨ ⨆ r, Ground (q < r) C ⊓ a r)

theorem proper_iff (a : Cut.{u}) :
    Truth (proper a) (fun _ G => ∃ x, Tracks G a x) := by
  have t := (((someCount (fun q => Truth.atom (a q))).and
    (someCount fun q => (Truth.atom (a q)).neg)).and
    (allCount fun q => allCount fun r => (truth_ground (q < r)).imp
      ((Truth.atom (a r)).imp (Truth.atom (a q))))).and
    (allCount fun q => (Truth.atom (a q)).imp (someCount fun r =>
      (truth_ground (q < r)).and (Truth.atom (a r))))
  unfold Truth at *
  filter_upwards [t] with M e G
  refine (e G).trans ?_
  unfold Tracks
  rw [← lower_real (p := fun q => G.holds (a q))]
  simp only [Lower,and_assoc]

def cmp (a b : Cut.{u}) : C.{u} := ⨅ q, a q ⇨ b q

theorem cmp_iff (a b : Cut.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ x y, Tracks G a x → Tracks G b y →
      (G.holds (cmp a b) ↔ x ≤ y) := by
  have t := allCount fun q => (Truth.atom (a q)).imp (Truth.atom (b q))
  unfold Truth at t
  filter_upwards [t] with M m G x y r s
  refine (m G).trans ⟨fun h => ?_,fun h q g => (s q).mpr (((r q).mp g).trans_le h)⟩
  exact le_of_forall_rat_lt_imp_le fun q e => ((s q).mp (h q ((r q).mpr e))).le

def work (f : ℝ × ℝ → ℝ) (a b : Cut.{u}) : Cut.{u} :=
  imageTable f (fun _ => a) (fun _ => b) 0

def At (G : Generic M C.{u}) (a : Cut.{u}) (x : ℝ) := Has M a ∧ Tracks G a x

def Computes (G : Generic M C.{u}) (f : ℝ × ℝ → ℝ) :=
  ∀ {a b : Cut.{u}} {x y}, At G a x → At G b y → ContinuousAt f (x,y) →
    At G (work f a b) (f (x,y))

theorem computes (f : ℝ × ℝ → ℝ) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, Computes G f := by
  filter_upwards [diagonalS fun a : Cut.{u} => diagonalS fun b : Cut.{u} =>
    (has (work f a b)).and (eval_calc f (fun _ => a) (fun _ => b))] with M m G a b x y u v h
  obtain ⟨k,r⟩ := m _ u.1 _ v.1
  exact ⟨k,r G (fun _ => x) (fun _ => y) (fun _ => u.2) (fun _ => v.2) (fun _ => h) 0⟩

def constCut (x : ℝ) : Cut.{u} := fun q => Ground ((q : ℝ) < x) C

def plusR (z : ℝ × ℝ) := z.1 + z.2
def mulR (z : ℝ × ℝ) := z.1 * z.2
def powR (z : ℝ × ℝ) := z.1 ^ z.2
def aveR (z : ℝ × ℝ) := (z.1 + z.2) / 2

structure Arithmetic (G : Generic M C.{u}) : Prop where
  valid : ∀ a : Cut.{u}, Has M a → (G.holds (proper a) ↔ ∃ x, Tracks G a x)
  le : ∀ {a b : Cut.{u}} {x y}, At G a x → At G b y → (G.holds (cmp a b) ↔ x ≤ y)
  add : Computes G plusR
  mul : Computes G mulR
  pow : Computes G powR
  ave : Computes G aveR
  rat : ∀ q : ℚ, At G (constCut ‖q‖) ‖q‖

theorem arithmetic : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Arithmetic G := by
  have p := proper_iff.{u}
  have c (q r : ℚ) := truth_ground (B := C.{u}) ((r : ℝ) < ‖q‖)
  unfold Truth at p c
  filter_upwards [diagonalS p,diagonalS fun a => diagonalS (cmp_iff.{u} a),
    computes.{u} plusR,computes.{u} mulR,computes.{u} powR,computes.{u} aveR,
    countably fun q : ℚ => (has (constCut.{u} ‖q‖)).and (countably (c q))]
    with M v l a m r b t G
  exact ⟨fun i hi => v _ hi G,fun g k => l _ g.1 _ k.1 G _ _ g.2 k.2,
    a G,m G,r G,b G,fun q => ⟨(t q).1,fun y => (t q).2 y G⟩⟩

namespace Arithmetic
variable (t : Arithmetic G) {a b : Cut.{u}} {x y : ℝ}
include t
theorem plus (r : At G a x) (s : At G b y) : At G (work plusR a b) (x + y) :=
  t.add r s (continuousAt_fst.add continuousAt_snd)
theorem times (r : At G a x) (s : At G b y) : At G (work mulR a b) (x * y) :=
  t.mul r s (continuousAt_fst.mul continuousAt_snd)
theorem power (r : At G a x) (s : At G b y) (pos : 0 < y) : At G (work powR a b) (x ^ y) :=
  t.pow r s (Real.continuousAt_rpow _ (Or.inr pos))
theorem average (r : At G a x) (s : At G b y) : At G (work aveR a b) ((x + y)/2) :=
  t.ave r s ((continuousAt_fst.add continuousAt_snd).div_const 2)

end Arithmetic
end IU1796.Selector
