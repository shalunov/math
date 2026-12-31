import MartinLR.ScheduleReader
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal
open RR.Internal.Rounding
universe u
variable {M : Model.{u}} {x y z : Real M} {a b d e i j n q w k l m p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f g : Fn M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
open RR.Internal.Listing.Lottery (Coins)
open RR.Internal.Listing.Lottery.Shift.Energy (cond)

def schedule (H : N M → Real M → N M → Fn M) := plan (pad H)

def raw (H : N M → Real M → N M → Fn M) (d n q i : N M) (x r t : Real M) :=
  H n (vd (schedule H) d x (join r t)) q i

def up (H : N M → Real M → N M → Fn M) (d n q : N M) (x r t : Real M) :=
  positive (pad H) d n (plus n q) x r t

def down (H : N M → Real M → N M → Fn M) (d n q : N M) (x r t : Real M) :=
  negative (pad H) d n (plus n q) x r t

theorem column_eq (d n : N M) (h : i < pow q) (x r : Real M) :
    column (pad H) d n (plus n q) i x r = raw H d n q i x r :=
  funext fun _ => pad_read h

theorem signed_raw (e : GridDef H) (d n : N M) (h : i < pow q)
    (x r t : Real M) (c : Coins m) (w : c.width = pos (schedule H) (S d)) :
    cond c (raw H (S d) n q i x r) (pos (schedule H) d) t =
        stretch (up H d n q x r t i) (pos (schedule H) d) ∧
    cond c (raw H d n q i x r) (pos (schedule H) d) t =
        stretch (down H d n q x r t i) (pos (schedule H) d) := by
  have z := signed_conditional (pad_def e) d n (plus n q) i x r t c w
  rw [column_eq _ _ h,column_eq _ _ h] at z
  exact z

theorem growing (a : Inside f) (h : k ≤ l) : accum f k ≤ accum f l := by
  obtain ⟨r,rfl⟩ := apart h
  apply D.ind (r:=fun r => accum f k ≤ accum f (plus k r)) _ _ _ r
  · exact (Num.const _).le (accumD a ((Num.const k).add (Num.norm (V.root M))))
  · rw [p0]; exact refl _
  intro d w
  rw [ps,accum_s a]
  exact ll w (leP _ _)

theorem restricted (e : GridDef H) (d n q : N M) (x r t : Real M) :
    normOne q (up H d n q x r t) (down H d n q x r t) ≤ drift (pad H) d n (plus n q) := by
  have a : GridDef (pad H) := pad_def e
  have u : Inside (up H d n q x r t) := rows_in a (nextSeq (clock a).inside d x r t) _ _ _
  have v₀ : Inside (down H d n q x r t) := rows_in a
    (constSeq (vd (schedule H) d x (join r t))) _ _ _
  exact ll (growing (dist_in u v₀) (show pow q ≤ pow (plus n q) from scale_order 1 (leQ n q)))
    (conditioned_le a d n (plus n q) x r t)

theorem padded_mass (n q : N M) : mass (plus n q) = stretch (mass q) (ev n) := by
  rw [mass,mass,pow,pow,comm n q,stretch_assoc,stretch_assoc,stretch_swap (stretch 1 q) n q]
  exact (stretch_assoc _ _ _).symm

/-- Unscaled signed changes are controlled by the original grid mass
after delaying the geometric estimate by twice the row index. -/
theorem row_bound (a : Majorant (pad H)) (e : GridDef H) (h : plus p (ev n) ≤ d) :
    Later fun q => ∀ x r t, stretch (normOne q (up H d n q x r t)
      (down H d n q x r t)) p ≤ stretch (mass q) (width (schedule H) d) := by
  obtain ⟨b,t⟩ := drift_bound a d n
  refine ⟨b,fun q l x r u => ?_⟩
  have j := t (plus n q) (ll l (leQ _ _))
  dsimp only at j ⊢
  rw [padded_mass,stretch_swap] at j
  apply cancel_stretch (n:=ev n)
  rw [←stretch_assoc]
  exact ll (stretch_mono _ (restricted e d n q x r u)) (ll (scale_order _ h) j)

theorem tail_bound (a : Majorant (pad H)) (n p : N M) (h : plus p (ev n) < m) :
    Later fun q => stretch (tailCost (pad H) n (plus p (ev n)) m (plus n q)) p ≤
      ev (stretch (mass q) (pos (schedule H) m)) := by
  obtain ⟨b,t⟩ := summable a n h
  refine ⟨b,fun q l => ?_⟩
  have j := t (plus n q) (ll l (leQ _ _))
  dsimp only at j ⊢
  rw [padded_mass,stretch_swap (mass q),stretch_assoc] at j
  apply cancel_stretch (n:=ev n)
  change _ ≤ stretch (plus _ _) _
  rw [stretch_add]
  exact j

end MartinLR.Signed
