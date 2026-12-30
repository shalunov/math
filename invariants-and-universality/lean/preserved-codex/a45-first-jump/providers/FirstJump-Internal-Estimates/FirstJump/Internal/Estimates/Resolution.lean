import FirstJump.Internal.Estimates.Transport

/-! Finite decoders for observations continuous almost everywhere.
AD is the monograph's internal determinacy hypothesis. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal RR.Internal.Listing
variable {T : Real M → Real M} {m n b R B : N M}

theorem nested_price {P : N M → Real M → Prop} (ad : AD M)
    (d : ChoiceDef M P) (g : nested P) (e : ∀ i, Thin (P i) (S b)) :
    Thin (discarded P) b := by
  let Q := fun i x => ¬discarded P x ∨ P i x
  have w : ChoiceDef M Q := fun i x => ((discardedR d x).neg).or (d i x)
  have l : nested Q := fun z x t => t.imp id (g z x)
  have u (x) : ∃ i, Q i x := by
    by_cases p : discarded P x
    · obtain ⟨i,h⟩ := p
      exact ⟨i,.inr h⟩
    exact ⟨0,.inl p⟩
  obtain ⟨n,t⟩ := eventual_all ad w l u (S b)
  exact ((e n).either t).sub fun x y =>
    if h : P n x then .inl h else .inr (fun p => p.elim (fun q => q y) h)

def resolves (T : Real M → Real M) (m n : N M) (x : Real M) :=
  ∀ y, Agree x y n → Agree (T x) (T y) m

def Regular (T : Real M → Real M) :=
  InModel T ∧ ∀ m, NullSet (fun x => ¬∃ n, resolves T m n x)

theorem resolvesD (h : InModel T) (m : N M) : ChoiceDef M (resolves T m) := by
  intro Γ A I X i x
  unfold resolves
  apply D.allR
  let y := RV.view (V.last A)
  exact (agreeD x.up y i.up).imp (agreeD (h x.up) (h y) (Num.const m))

theorem resolvesL (T : Real M → Real M) (m n : N M) : Local n (resolves T m n) :=
  fun _ y e p z t i l => (p y e i l).symm.trans
    (p z (fun j s => (e j s).trans (t j s)) i l)

theorem resolves_mono (T : Real M → Real M) (m : N M) : nested (resolves T m) :=
  fun e _ p y t => p y (t.mono e)

def decode (cr : Coins R) (cm : Coins B) (T : Real M → Real M) (x : Real M) :=
  Grid.digit cm (T (point cr (Grid.digit cr x)))

theorem decode_exact (cr : Coins R) (cm : Coins B) (x : Real M)
    (e : resolves T cm.width cr.width x) :
    decode cr cm T x = Grid.digit cm (T x) := by
  have g := point_eq cr x
  unfold decode
  apply (Grid.digit_iff cm (Grid.digit_get cm (T x)).1 _).mpr
  rw [(Grid.digit_get cm (T x)).2]
  exact (cyl_eq (e _ (fun i l => (g i l).symm))).symm

theorem decoder (cr : Coins R) (cm : Coins B) (h : InModel T) :
    Decoder cr cm T (resolves T cm.width cr.width) (decode cr cm T) where
  region := fun x => resolvesD h _ (Num.const _) x
  localD := resolvesL _ _ _
  measured := fun x => Grid.digitD cm (h (pointD cr (Grid.digitD cr x)))
  window := by
    intro x y e
    have v := (Grid.digit_iff cr (Grid.digit_get cr y).1 x).mpr
      ((cyl_eq e).trans (Grid.digit_get cr y).2.symm)
    unfold decode
    rw [v]
  range := fun _ _ => (Grid.digit_get cm _).1
  accurate := fun b => empty_price (fun x p => p.2 (decode_exact cr cm x p.1)) b

def pull (T : Real M → Real M) (E : Real M → Real M → Prop) (y : Real M) :=
  E (T (lane 0 y)) (lane 1 y)

theorem pull_cylinder {E : Real M → Real M → Prop} {a : Dyad M}
    (ad : AD M) (c : Regular T) (law : Marginal T a)
    (d : PairRegion M E) (l : PairLocal m n E)
    (p : Thin (dual E) (plus a.num (S (S b)))) : Thin (pull T E) b := by
  let P := fun i x => resolves T m i (lane 0 x) ∧ pull T E x
  have w : ChoiceDef M P := fun i x => (resolvesD c.1 m i (laneD (Num.const _) x)).and
    (d (c.1 (laneD (Num.const _) x)) (laneD (Num.const _) x))
  have g : nested P := fun e _ t => ⟨resolves_mono T m e _ t.1,t.2⟩
  have e (i) : Thin (P i) (S (S b)) := by
    obtain ⟨cr,u⟩ := widthCoins i
    obtain ⟨cm,v⟩ := widthCoins m
    obtain ⟨cu,r⟩ := widthCoins n
    have loc : PairLocal cm.width cu.width E := by rw [v,r]; exact l
    apply ((decoder cr cm c.1).realize law d loc p).sub
    rintro y ⟨h,t⟩
    have h' : resolves T cm.width cr.width (lane 0 y) := by rw [v,u];exact h
    refine ⟨h',?_⟩
    rw [decode_exact cr cm _ h']
    exact loc _ _ _ _ (fun j k => (point_eq cm (T (lane 0 y)) j k).symm) (fun _ _ => rfl) t
  apply ((nested_price ad w g e).either (lane_price 0 (c.2 m (S b)))).sub
  intro x t
  by_cases q : ∃ i, resolves T m i (lane 0 x)
  · obtain ⟨i,f⟩ := q
    exact .inl ⟨i,f,t⟩
  exact .inr q

end FirstJump.Internal.Estimates
