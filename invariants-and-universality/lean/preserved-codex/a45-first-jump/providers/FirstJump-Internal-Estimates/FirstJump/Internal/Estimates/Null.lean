import FirstJump.Internal.Estimates.Resolution

/-! Product outer nullity from arbitrary precision open pair covers.
The integrand may depend on the chosen vertex. The exceptional set
is pulled back at each finite vertex *before* taking a countable union. -/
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
variable {T : Real M → Real M} {m n b : N M} {E : Real M → Real M → Prop}
   {a : Dyad M}

def PairNull (E : Real M → Real M → Prop) :=
  ∀ b, ∃ V, OpenEvent V ∧ (∀ x y, E x y → V x y) ∧ Thin (dual V) b

def core (E : Real M → Real M → Prop) (m : N M) (x y : Real M) :=
  ∀ r u, Agree x r m → Agree y u m → E r u

theorem coreD {I : Γ → N M} {X Y : Γ → Real M} (e : PairRegion M E)
    (i : Num A I) (x : RV A X) (y : RV A Y) :
    D A (fun z => core E (I z) (X z) (Y z)) := by
  unfold core
  apply D.allR
  apply D.allR
  let r := RV.view (V.last A)
  let u := RV.view (V.last A.up)
  exact (agreeD x.up.up r.up i.up.up).imp
    ((agreeD y.up.up u i.up.up).imp (e r.up u))

theorem coreL (m : N M) : PairLocal m m (core E m) :=
  fun _ _ _ _ e f h u v r s => h u v (fun j k => (e j k).trans (r j k))
    (fun j k => (f j k).trans (s j k))

theorem pull_open (ad : AD M) (c : Regular T) (law : Marginal T a)
    (e : OpenEvent E) (p : Thin (dual E) (plus a.num (S (S (S b))))) :
    Thin (pull T E) b := by
  let P := fun i => pull T (core E i)
  have d : ChoiceDef M P := fun i x => coreD e.region i (c.1 (laneD (Num.const _) x))
    (laneD (Num.const _) x)
  have g : nested P := fun l _ h u v r s => h u v (r.mono l) (s.mono l)
  have t (i) : Thin (P i) (S b) :=
    pull_cylinder ad c law (fun x y => coreD e.region (Num.const i) x y) (coreL i)
      (p.sub (fun _ h => h _ _ (fun _ _ => rfl) (fun _ _ => rfl)))
  exact (nested_price ad d g t).sub (fun _ h => e.neighborhood _ _ h)

theorem pull_null (ad : AD M) (c : Regular T) (law : Marginal T a)
    (e : PairNull E) : NullSet (pull T E) := by
  intro b
  obtain ⟨V,d,g,p⟩ := e (plus a.num (S (S (S b))))
  exact (pull_open ad c law d p).sub (fun _ h => g _ _ h)

theorem finite_exceptions {Z : N M → Real M → Real M → Prop}
    (ad : AD M) (c : Regular T) (law : Marginal T a)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {I X Y}, Num A I → RV A X → RV A Y →
      D A (fun z => Z (I z) (X z) (Y z)))
    (e : ∀ i, PairNull (Z i)) :
    NullSet (fun y => ∃ i, Z i (T (lane 0 y)) (lane 1 y)) :=
  fun b => thin_sum (F:=fun i => pull T (Z i)) ad
    (fun i y => d i (c.1 (laneD (Num.const _) y)) (laneD (Num.const _) y))
    (fun i => pull_null ad c law (e i) (plus b (S i)))

/-- Restricting to a prefix and to a selected cylinder only shrinks the
exceptional event. The vertex may depend on the entire sampled tape. -/
theorem ae_selected {Z : Real M → Real M → Real M → Prop}
    {v : Real M → Real M} {p : N M → Real M}
    (ad : AD M) (c : Regular T) (law : Marginal T a)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {U X Y}, RV A U → RV A X → RV A Y →
      D A (fun z => Z (U z) (X z) (Y z)))
    (e : ∀ z, PairNull (Z z))
    (s : ∀ {Γ : Type u} {A : Ctx M Γ} {I}, Num A I → RV A (fun z => p (I z)))
    (g : ∀ y, ∃ i, p i = v y) (P : Real M → Prop) (q : Selector M) :
    NullSet (fun y => P y ∧ q.Hit (lane 0 y) (lane 1 y) ∧
      Z (v y) (T (lane 0 y)) (lane 1 y)) := by
  intro b
  apply (finite_exceptions (Z:=fun i => Z (p i)) ad c law
    (fun i => d (s i)) (fun i => e (p i)) b).sub
  rintro y ⟨_,_,h⟩
  obtain ⟨i,t⟩ := g y
  exact ⟨i,by rw [t];exact h⟩

end FirstJump.Internal.Estimates
