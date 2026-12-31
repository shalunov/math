import CohenInternal.Deadline
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

variable {v : N M}

/-- A bookkeeping operator for the averaging argument. Tickets not
selecting the particular bin are deliberately counted as successes. -/
def Skips (p q : Op M) (z : N M) :=
  ∀ j t w X, Hits q X (cp (cp j t) w) ↔ ¬Mask (hi t) z ∨ Hits p X (cp (cp j t) w)

theorem skip_program (p : Op M) (z : N M) : ∃ q, Skips p q z := by
  have a : Test (fun i X => Hits p X i) := ⟨p,fun _ _ => Iff.rfl⟩
  obtain ⟨q,d⟩ := (test_check (Listing.maskPC ident.left.right.right (kon z)).neg).either a
  refine ⟨q,fun j t w X => ?_⟩
  simp only [←d,lo_cp,hi_cp]

theorem skip_bound {r : Op M} {V Y : Real M} (z : Skips r q (Cyl Z k))
    (l : ReverseTable (indexed (hi (hi (hi e)))) p)
    (f : MixForward A n e p r)
    (a : Output (lo (hi e)) (join (join (bank A T n n) G) R) V)
    (b : Output (lo (hi (hi e))) (join (join (bank A T n n) G) R) Y)
    (o : Output (hi (hi (hi e))) (join (join A V) Y) Z)
    (s : Thin (Follows (indexed (hi (hi (hi e)))) (join A V) Z k) (reserve j u))
    (d : h = mixRate n j u) :
    Rare ((mixSeries h).tickets k) (plus (three M) (requestError n h))
      (fun i => ¬Hits q (graph (join (join (bank A T n n) G) R)) ((mixSeries h).args j u k i)) := by
  let X := join (bank A T n n) G
  apply bin_price s d (missedD q X R ((mixSeries h).args_in j u k))
  intro i t
  have c := mixSeries_spec h k i
  have x := not_or.mp (fun v => t ((z j ((mixSeries h).table (cp k i)) u _).mpr v))
  have y := not_not.mp x.1
  refine ⟨((c.2 _).mp y).2,fun v => ?_⟩
  exact x.2 (mixed_hit l f a b o (by rw [c.1];exact y) v)

theorem skip_not_selected {r : Op M} (z : Skips r q (Cyl Z k))
    (a : InCyl G (look w n))
    (c : (canon (slots k) (pow h)).get i (Cyl Z k) = 0)
    (x : MixTicketMiss r B n w ((mixSeries h).args j w k i)) :
    ¬Majority (look w (S n)) (fun R =>
      Hits q (graph (join (join B G) R)) ((mixSeries h).args j w k i)) := by
  intro t
  apply x
  refine ⟨G,a,t.mono (fun R v => ?_)⟩
  have y := (z _ _ _ _).mp v
  exact y.resolve_left (fun e => e (((mixSeries_spec h k i).2 _).mpr ⟨⟨Z,rfl⟩,c⟩))

end CohenWords.Internal
