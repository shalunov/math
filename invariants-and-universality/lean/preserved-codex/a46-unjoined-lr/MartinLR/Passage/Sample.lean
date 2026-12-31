import MartinLR.Passage.Histogram
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {H : Reports M} {P : Return M} {G : Process M} {c₀ : Coins m}
variable {r : Real M} {k₀ d₀ : N M}

/-- Projected data at resolution c.width. Every terminal leaf still
in the closed approximation carries the first t orders from an actual
witness on the same t-cylinder. Nothing above the input pays for prices. -/
structure Sampled (B X : Real M) (P : Return M) (G : Process M)
    (c : Coins m) (C t : N M) : Prop where
  large : t ≤ c.width
  code : Scalar G
  known : ∀ n, n < t → Window c.width (G n)
  extendsReal : ∀ y, Reading.leftIn B c.width y → ∃ x Z W, Agree y x t ∧
    Inside W ∧ Summable (universal (join X x)) Z W C ∧
    ∀ i, i < t → G i y = W i ∧ (finished P t i x → P.word i x = Cyl Z i)

def active (P : Return M) (B : Real M) (d t i : N M) (x : Real M) :=
  Reading.leftIn B d x ∧ finished P t i x
def payout (P : Return M) (G : Process M) (B : Real M) (d t i : N M) (x : Real M) :=
  if active P B d t i x then look (G i x) (P.word i x) else 0

theorem payoutD (P : Return M) (g : Scalar G) (B : Real M) (d t : N M) :
    Scalar (payout P G B d t) := by
  intro Γ A i x a r
  apply Num.cond (p:=fun z => active P B d t (i z) (x z)) _
    ((g a r).look (P.wordD a r)) (Num.const _)
  exact (Reading.leftR B d r).and (finishD P (Num.const _) a r)

theorem Sampled.payoutW (a : Sampled B X P G c₀ C t) (i : N M) (u : i < t) :
    Window c₀.width (payout P G B c₀.width t i) := by
  intro x y h
  have v (x y : Real M) (d : Agree x y c₀.width) (b : active P B c₀.width t i x) :
      active P B c₀.width t i y ∧ P.word i x = P.word i y :=
    ⟨⟨Reading.leftL _ _ x y d b.1,(same_return b.2 (d.mono a.large)).1⟩,
      (same_return b.2 (d.mono a.large)).2.2.symm⟩
  unfold payout
  by_cases b : active P B c₀.width t i x
  · rw [ite_eq_left b,ite_eq_left (v x y h b).1,a.known _ u _ _ h,(v x y h b).2]
  rw [ite_eq_right b,ite_eq_right (fun z => b (v y x (fun i l => (h i l).symm) z).1)]

theorem Sampled.price (a : Sampled B X P G c₀ C t) (v : Observer X L e) (y : Real M) :
    partialSum (charged (payout P G B c₀.width t) (weights L t)) t y ≤
      stretch (stretch C (S e)) t := by
  have d := tapeIn (chargeD (P:=weights L t) (payoutD P a.code B c₀.width t) (v.measurable t)) y
  by_cases z : Reading.leftIn B c₀.width y
  · obtain ⟨x,Z,W,h,g,b,q⟩ := a.extendsReal y z
    apply ll _ (uniform_paid g (v.semi x) (v.code x) b t t)
    apply sigma_mono d ((v.semi x).comp.costIn g Z t)
    intro i l
    change times (payout _ _ _ _ _ i y) (L y i t) ≤ times (look (W i) (Cyl Z i)) (L x i t)
    have m : L y i t = L x i t := v.prior t i y x (h.mono (le_of_lt l))
    rw [m,payout]
    split
    · rename_i w
      rw [(q i l).1,(same_return w.2 h).2.2.symm,(q i l).2 (same_return w.2 h).1]
      exact refl _
    rw [times0]
    exact zle _
  apply ll (b:=times t 0) (sigma_mono d (inside_const _) ?_)
  · rw [times_zero]
    exact zle _
  intro i _
  change times (payout _ _ _ _ _ i y) _ ≤ 0
  rw [payout,ite_eq_right (fun w => z w.1),times0]
  exact refl _

theorem Sampled.stopped (a : Sampled B X P G c₀ C t) (v : Observer X L e) :
    Energy.mass c₀ (partialSum (charged
      (halted c₀ (payout P G B c₀.width t) (limitTime P t)) (weights L t)) t) ≤
      times m (times m (stretch (stretch C (S e)) t)) := by
  have f : Scalar (payout P G B c₀.width t) := payoutD P a.code B _ _
  rw [stopping_system (P:=weights L t) c₀ f (v.measurable t) (limitTimeD P t)
    a.payoutW (fun i _ => v.prior t i) (fun _ l => P.stop c₀ (le_of_lt l) a.large)]
  exact left_mono _ (mass_mono c₀ (Scalar.row (sumD (chargeD f (v.measurable t))) t)
    (constM _) (a.price v))

theorem return_cell (P : Return M) (g : finished P t n r) (B : Real M) (G : Process M)
    (c : Coins m) :
    halted c (payout P G B c.width t) (limitTime P t) n r =
      cond c (fun y => if Reading.leftIn B c.width y then look (G n y) (P.word n r) else 0)
        (P.time n r) r := by
  unfold halted stopped limitTime
  rw [ite_eq_left g,Energy.cond,Energy.cond]
  apply congrArg (Energy.mass c)
  funext y
  have b : Agree r (patch (P.time n r) r y) (P.time n r) := by
    intro j l
    rw [patch_bit,ite_eq_left l]
  obtain ⟨v,h,w⟩ := P.first n _ _ g.1 b
  have u : finished P t n (patch (P.time n r) r y) := ⟨v,ll (.inl h) g.2⟩
  unfold payout active
  rw [w]
  split
  · rename_i z
    rw [ite_eq_left z.1]
  rename_i z
  rw [ite_eq_right (fun a => z ⟨a,u⟩)]

end MartinLR.Weighted
