module
public import WeightedNewtonScale16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

def gap (J:ℕ):ℝ:=1/(3*((J+1)^2+1:ℕ))
theorem gap_pos (J:ℕ):0<gap J:=by unfold gap;positivity
def score {J:ℕ}(h:Fin (J+1)→ℝ)(ell:ℝ)(i:Fin (J+1)):=h i-i.val*ell
theorem separated_winner (J:ℕ)(A:Finset (Fin (J+1)))(ne:A.Nonempty)(h:Fin (J+1)→ℝ)(a:ℝ):
    ∃ell∈Icc a (a+1),∃k∈A,∀j∈A,j≠k→score h ell j+gap J≤score h ell k:=by
  classical
  let cross (u:Fin (J+1)×Fin (J+1)):ℝ:=(h u.1-h u.2)/((u.1.val:ℝ)-u.2.val)
  obtain ⟨ell,he,far⟩:=grid_misses cross a
  have ff(i j:Fin (J+1)):gap J≤|ell-cross (i,j)|:=by
    have t:=far (i,j);simpa [gap,Fintype.card_prod,pow_two,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using t
  obtain ⟨k,kin,win⟩:=A.exists_max_image (score h ell) ne
  refine ⟨ell,he,k,kin,?_⟩
  intro j jj nj
  let d:ℝ:=(k.val:ℝ)-j.val
  have large:1≤|d|:=by
    dsimp [d];rcases lt_or_gt_of_ne (show k.val≠j.val from fun e=>nj (Fin.ext e.symm)) with lt|gt
    · have p:(k.val:ℝ)+1≤(j.val:ℝ):=by exact_mod_cast lt
      rw [abs_of_neg (by linarith : (k.val:ℝ)-(j.val:ℝ)<0)];linarith
    · have p:(j.val:ℝ)+1≤(k.val:ℝ):=by exact_mod_cast gt
      rw [abs_of_nonneg (by linarith : 0≤(k.val:ℝ)-(j.val:ℝ))];linarith
  have dn:d≠0:=by intro eq;rw [eq,abs_zero] at large;linarith
  have exactDiff:score h ell k-score h ell j=(cross (k,j)-ell)*d:=by
    change h k-k.val*ell-(h j-j.val*ell)=((h k-h j)/d-ell)*d
    rw [sub_mul,div_mul_cancel₀ _ dn];dsimp [d];ring
  have absdiff:gap J≤|score h ell k-score h ell j|:=by
    rw [exactDiff,abs_mul,abs_sub_comm];exact (ff k j).trans (le_mul_of_one_le_right (abs_nonneg _) large)
  rw [abs_of_nonneg (sub_nonneg.mpr (win j jj))] at absdiff
  linarith
end EACJensen16
end
