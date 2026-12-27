import CutRelations1796

/-! Simultaneous graph names for the ordered field and real power.
Inverse takes zero to zero. Power uses every positive exponent in the field. -/
noncomputable section
namespace IU1796.Selector
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {F : Subfield ℝ}

def sameCut (a b : Cut.{u}) := cmp a b ⊓ cmp b a

theorem equal_iff (m : Arithmetic G) {a b : Cut.{u}} {x y : ℝ} (p : At G a x) (q : At G b y) :
    G.holds (sameCut a b) ↔ x = y :=
  G.inf.trans (((m.le p q).and (m.le q p)).trans le_antisymm_iff.symm)

def invR (z : ℝ × ℝ) := z.1⁻¹
def negR (z : ℝ × ℝ) := -z.1
def absR (z : ℝ × ℝ) := |z.1|

def eqOp (f : ℝ × ℝ → ℝ) : Test.{u} := fun a b c => sameCut (work f a b) c
def orderOp : Test.{u} := fun a b c => cmp a b ⊓ sameCut a c

def invOp : Test.{u} := fun a b c =>
  (sameCut a (constCut 0) ⇨ sameCut c (constCut 0)) ⊓
    ((sameCut a (constCut 0))ᶜ ⇨ eqOp invR a b c)

def powerOp : Test.{u} := fun a b c => b 0 ⊓ eqOp powR a b c

theorem inv_test (a b c : Cut.{u}) :
    Truth (invOp a b c) (fun _ G =>
      (G.holds (sameCut a (constCut 0)) → G.holds (sameCut c (constCut 0))) ∧
      (¬G.holds (sameCut a (constCut 0)) → G.holds (eqOp invR a b c))) :=
  ((Truth.atom _).imp (Truth.atom _)).and ((Truth.atom _).neg.imp (Truth.atom _))

theorem inverse :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ F : Subfield ℝ,
      Matches G invOp (fun x _ z : F => x⁻¹ = z) := by
  have t := inv_test.{u}
  unfold Truth at t
  filter_upwards [arithmetic.{u},computes.{u} invR,diagonalS fun a => diagonalS fun b =>
    diagonalS (t a b)] with M m i e G F a b c x y z p q r
  dsimp only
  have zero := (m G).rat 0
  rw [norm_zero] at zero
  rw [e _ p.1 _ q.1 _ r.1 G,equal_iff (m G) p zero,equal_iff (m G) r zero,
    ← Subtype.val_inj,Subfield.coe_inv]
  by_cases k : x.val = 0
  · simp [k,eq_comm]
  · have l := i G p q (continuousAt_fst.inv₀ k)
    exact ⟨fun h => (equal_iff (m G) l r).mp (h.2 k),
      fun h => ⟨fun hk => (k hk).elim,fun _ => (equal_iff (m G) l r).mpr h⟩⟩

def FieldGraphs (h : Model G K fixedTheta) (sl : Slots M C.{u})
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G) : Prop :=
  NamedRelation h sl hf (fun x y z => x ≤ y ∧ x = z) ∧
  NamedRelation h sl hf (fun x y z => x + y = z) ∧
  NamedRelation h sl hf (fun x y z => x * y = z) ∧
  NamedRelation h sl hf (fun x _ z => -x = z) ∧
  NamedRelation h sl hf (fun x _ z => x⁻¹ = z) ∧
  NamedRelation h sl hf (fun x _ z => |x| = z) ∧
  NamedRelation h sl hf (fun x y z => ∃ hy : 0 < y, expPower hf pw x y hy = z)

theorem field_graphs :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (h : Model G K fixedTheta) (sl : Slots M C.{u})
      (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G),
      FieldGraphs h sl hf pw := by
  filter_upwards [arithmetic.{u},computes.{u} negR,computes.{u} absR,inverse.{u},
    realize_relation orderOp.{u},realize_relation (eqOp.{u} plusR),realize_relation (eqOp.{u} mulR),
    realize_relation (eqOp.{u} negR),realize_relation invOp.{u},realize_relation (eqOp.{u} absR),
    realize_relation powerOp.{u}] with M m n ab i o a t d r e w G h sl F hf pw
  have k := m G
  refine ⟨o G h sl F hf _ ?_,a G h sl F hf _ ?_,t G h sl F hf _ ?_,d G h sl F hf _ ?_,
    r G h sl F hf _ (i G F),e G h sl F hf _ ?_,w G h sl F hf _ ?_⟩
  · intro _ _ _ x y z p q s
    exact G.inf.trans ((k.le p q).and ((equal_iff k p s).trans Subtype.val_inj))
  · intro _ _ _ x y z p q s
    exact (equal_iff k (k.plus p q) s).trans (Subtype.val_inj (a := x+y) (b := z))
  · intro _ _ _ x y z p q s
    exact (equal_iff k (k.times p q) s).trans (Subtype.val_inj (a := x*y) (b := z))
  · intro _ _ _ x y z p q s
    exact (equal_iff k (n G p q continuousAt_fst.neg) s).trans (Subtype.val_inj (a := -x) (b := z))
  · intro _ _ _ x y z p q s
    have av : (|x| : F).val = |x.val| := by
      rcases le_total 0 x with pos | neg
      · rw [abs_of_nonneg pos,abs_of_nonneg (show 0 ≤ x.val from pos)]
      · rw [abs_of_nonpos neg,abs_of_nonpos (show x.val ≤ 0 from neg)]
        rfl
    dsimp only
    rw [← Subtype.val_inj,av]
    exact equal_iff k (ab G p q continuousAt_fst.abs) s
  · intro _ _ _ x y z p q s
    rw [powerOp,G.inf,q.2,Rat.cast_zero]
    constructor
    · rintro ⟨pos,v⟩
      exact ⟨pos,Subtype.ext ((equal_iff k (k.power p q pos) s).mp v)⟩
    · rintro ⟨pos,rfl⟩
      exact ⟨pos,(equal_iff k (k.power p q pos) s).mpr rfl⟩

end IU1796.Selector
