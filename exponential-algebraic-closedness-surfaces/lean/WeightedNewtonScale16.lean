module
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Data.Fintype.Card
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

/-- A mesh point misses every forbidden crossing by a uniform radius depending
only on the number of pairs, not on their heights. -/
theorem grid_misses {J:Type} [Fintype J](x:J→ℝ)(a:ℝ):
    let m:=Fintype.card J+1
    ∃ell∈Icc a (a+1),∀j,1/(3*(m:ℝ))≤|ell-x j|:=by
  intro m
  let grid (i:Fin m):ℝ:=a+i.val/(m:ℝ)
  have mp:0<(m:ℝ):=by dsimp [m];positivity
  have mem (i:Fin m):grid i∈Icc a (a+1):=by
    have lo:0≤(i.val:ℝ)/(m:ℝ):=by positivity
    have hi:(i.val:ℝ)≤m:=by exact_mod_cast i.isLt.le
    exact ⟨by dsimp [grid];linarith,by dsimp [grid];linarith [(div_le_one mp).mpr hi]⟩
  by_contra! h
  choose bad hb using (fun i:Fin m=>h (grid i) (mem i))
  have inj:Function.Injective bad:=by
    intro i j eq
    by_contra ne
    have sep:1≤|(i.val:ℝ)-j.val|:=by
      rcases lt_or_gt_of_ne (show i.val≠j.val from fun e=>ne (Fin.ext e)) with hi|hi
      · have lo:(i.val:ℝ) + 1 ≤ (j.val : ℝ):=by exact_mod_cast hi
        rw [abs_of_neg (by linarith : (i.val:ℝ)-j.val<0)];linarith
      · have lo:(j.val:ℝ) + 1 ≤ (i.val : ℝ):=by exact_mod_cast hi
        rw [abs_of_nonneg (by linarith : 0≤(i.val:ℝ)-j.val)];linarith
    have b1:=hb i;have b2:=hb j;rw [eq] at b1
    have s:|grid i-grid j|<2/(3*(m:ℝ)):=by
      calc
        _≤|grid i-x (bad j)|+|grid j-x (bad j)|:=abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm (x _) (grid j)])
        _< _:=by convert add_lt_add b1 b2 using 1 <;> ring
    have diff:grid i-grid j=((i.val:ℝ)-j.val)/(m:ℝ):=by dsimp [grid];ring
    rw [diff,abs_div,abs_of_pos mp] at s
    have sm:= (div_lt_iff₀ mp).mp s
    have red:2/(3*(m:ℝ))*(m:ℝ)=2/3:=by field_simp <;> ring
    rw [red] at sm;linarith
  have cc:=Fintype.card_le_of_injective bad inj
  rw [Fintype.card_fin] at cc;dsimp [m] at cc;omega
end EACJensen16
end
