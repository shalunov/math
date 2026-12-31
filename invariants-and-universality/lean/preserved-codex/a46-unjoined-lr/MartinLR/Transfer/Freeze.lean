import MartinLR.Transfer.SignStream
import MartinLR.Grid.Scores
import RR.ModelWindows

/-! Freezing a coded set of tape coordinates. Everything in the fair
coin calculation uses the receiver's actual resampling operation. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Grid
namespace SignStream
variable {n j t m : N M} {P : N M → Prop} {E : Real M → Prop} {k : Fn M}

theorem scale (a b : N M) : stretch a b = a * pow b :=
  (RR.Internal.Rounding.times_pow a b).symm

theorem aggregate (c : Coins m) {F : Real M → N M} (f : Measured F) (a t : N M)
    (v : ∀ x, stretch (F x) t ≤ a) :
    stretch (mass c F) t ≤ m*a := by
  rw [scale,Energy.mass,←sum_rmul (measured_in c f)]
  apply sum_cap (fnProd (measured_in c f) (inside_const _))
  intro i _
  rw [←scale]; exact v _

theorem freeze (p : LocalPred M P) (q : Region M E) (l : Local n E)
    (v : ∀ x, Thin (fun y => E (fill P x y)) t) :
    Thin E t := by
  obtain ⟨c,g⟩ := coins_at n
  have a : Local c.width E := by rwa [g]
  have u (x) : stretch (Schedule.score c P (ind E) x) t ≤ pow n := by
    let R := fun y => E (fill P x y)
    have f : Region M R := fun y => q (fillD p (RV.const _) y)
    have d : Local c.width R := by
      intro s y h
      apply a
      intro i t
      rw [fill_bit p,fill_bit p,h _ t]
    change stretch (mass c (ind R)) t ≤ pow n
    rw [ind_mass c f d,g]
    exact clopen_price f (by rwa [g] at d) (v x)
  have h := aggregate c (Schedule.scoreD c p (indM q)) _ _ u
  unfold Schedule.score at h
  rw [Schedule.fair_fill c p (indM q) (indW a),ind_mass c q a,g,scale] at h
  rw [show pow n * size E n * pow t = pow n * (size E n * pow t) by grind] at h
  apply RR.Internal.Reading.clopen_thin q l
  rw [scale]
  exact dropL (pow_pos _) h

theorem clopen_price_of_sections (u : Inside k) (h : Increasing k) (j : N M)
    (q : Region M E) (l : Local n E)
    (v : ∀ x, Thin (fun s => E (overwrite k j x s)) t) : Thin E t := by
  apply freeze (frozenD u j) q l
  intro x
  have d : Region M (fun s => E (overwrite k j x s)) :=
    fun s => q (overwriteD u _ (RV.const _) s)
  have a : Local n (fun s => E (overwrite k j x s)) :=
    fun _ _ e => l _ _ (write_local u h _ _ e)
  simpa only [fill_eq u h] using price u h j d a (v x)

/-- Bound an open event by checking arbitrary finite subevents separately
on the fresh stream. The clopen tester on that stream can depend on all
the frozen bits. -/
theorem open_of_sections (u : Inside k) (h : Increasing k) (j : N M)
    (q : Region M E) (l : Overt E)
    (v : ∀ x (Q : Real M → Prop) n, Region M Q → Local n Q →
      (∀ s, Q s → E (overwrite k j x s)) → Thin Q t) : Thin E t := by
  obtain ⟨U,e⟩ := solo_open q l
  have d : ChoiceDef M (stage U 0) := fun i x => stageD (RV.const _) (Num.const _) i x
  apply (union_price d (fun l _ => stage_mono l _) (fun _ => (stageL _ _ _).overt) ?_).sub
    (fun r h => (covered _ _ _).mp ((e r).mpr h))
  intro n
  apply clopen_price_of_sections u h j (stageR _ _ _) (stageL _ _ _)
  intro x
  apply v x _ n
  · exact fun s => stageD (RV.const _) (Num.const _) (Num.const _)
      (overwriteD u _ (RV.const _) s)
  · exact fun _ _ l => stageL _ _ _ _ _ (write_local u h _ _ l)
  exact fun _ a => (e _).mp (stage_open _ a)

theorem sign_law {z : Real M} (u : Inside k) (h : Increasing k) (j : N M)
    (q : Region M E) (l : Overt E)
    (f : ∀ x, ∃ (C : Real M → Prop) (n : N M), Region M C ∧ Local n C ∧
      Thin C (plus t (S (S j))) ∧ ∀ s, E (overwrite k j x s) →
        ∃ y, C y ∧ Affine.Unclipped (Affine.factor j) s z y) :
    Thin E t := by
  apply open_of_sections u h j q l
  intro x Q n p a g
  obtain ⟨C,m,b,c,d,v⟩ := f x
  exact Affine.fixed_input b p c a d (fun s l => v s (g _ l))

end SignStream
end MartinLR.Transfer
