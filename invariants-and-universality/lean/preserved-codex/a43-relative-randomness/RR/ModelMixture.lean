import RR.ModelStrictMesh
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

theorem positive_times (u : 0 < x) (v : 0 < y) : 0 < times x y := by
  rcases casesN y with rfl|⟨b,rfl⟩
  · exact (ir _ v).elim
  rw [times_s]
  exact tll u (leQ _ _)

theorem strict_times (u : x < y) (v : 0 < z) : times x z < times y z := by
  obtain ⟨b,e⟩ := apart (Sle.mpr u)
  rw [e,sp,show S (plus x b) = plus (plus x b) 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],
    add_times,unit_times,add_times]
  have t := strictR (plus (times x z) (times b z)) v
  rw [p0] at t
  exact llt (leP _ _) t

def mix (f g : Fn M) (l : N M) := accum (fun i => times (f i) (g i)) l

theorem high_average (q : Inside f) (u : Inside g) (pos : 0 < accum g l)
    (p : ∀ i, i < l → x ≤ stretch (f i) r) (v : 0 < x) (y₀ : y < pow b) :
    times y (times x (accum g l)) < stretch (mix f g l) (plus r b) := by
  have w : Inside (fun i => times (f i) (g i)) := by
    let i := Num.norm (V.root M)
    exact graph_exists (timesD ((FnV.fixed q).call i) ((FnV.fixed u).call i))
  have h := sub_times (shift_inside q r) u x p
  have e : (fun i => times (stretch (f i) r) (g i)) =
      fun i => stretch (times (f i) (g i)) r := funext fun _ => times_scale _ _ _
  rw [e,accumulated w] at h
  have c := strict_times y₀ (positive_times v pos)
  rw [times_pow] at c
  rw [mix,stretch_assoc]
  exact tll c (stretch_mono b h)

theorem mass_pos (d h t : N M) : 0 < stretch (volume h (pow d)) t := by
  rw [dyadic_volume,pow,← stretch_assoc]
  exact pow_pos _

def Answer (U C : N M → N M → Prop) (d h r k : N M) :=
  SeqDef M C ∧ (∀ i w, C i w → U i w) ∧
    stretch k (plus d h) ≤ stretch (gridSize C (pow d)) r

/-- The mixture denominator is the grid volume times the digit scale
times the total weight. No uniform selection of the successful response
or the strict mesh is used. -/
def LowerMixture (V : Real M) (j e x y : N M) :=
  ∀ a b, times a y < stretch x b → ¬OpenMass.AtMost V (cp j e) b a

theorem mixture_low {V : Real M} {e : N M}
    (h₀ : Ceiling V l j₀ (plus r b) a) (s : a < pow b) (e₀ : e < l)
    (q : Inside f) (u : Inside g) (pos : 0 < accum g n) (v : 0 < x)
    (m₀ : LowerMixture V j₀ e (mix f g n) (times x (accum g n))) :
    ∃ i, i < n ∧ stretch (f i) r < x := by
  apply Classical.byContradiction
  intro fail
  have p (i) (h : i < n) : x ≤ stretch (f i) r :=
    (total _ _).resolve_right (fun y => fail ⟨i,h,y⟩)
  exact m₀ a _ (high_average q u pos p v s) (h₀ _ e₀)

end RR.Internal.Energy
