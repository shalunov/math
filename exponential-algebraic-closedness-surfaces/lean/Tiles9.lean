module
public import Products9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
variable {p r B : ℕ} {I : Type}

theorem mass_bump (a : Index p) (i : Fin p) : massIndex (bump a i) = massIndex a + 1 := by
  simp [massIndex,bump,Finset.sum_add_distrib,eq_comm]

def step (B : ℕ) : ℝ := 2 / ((2 * B:ℕ) + (2:ℝ))
abbrev Grid (p B : ℕ) := Fin p → Fin (2*B+1)
def tile (i : Grid p B) (x : Space p) : Space p :=
  fun j => ((i j).val + 2 * x j) / ((2*B:ℕ)+(2:ℝ))

theorem tile_inside (i : Grid p B) {x : Space p} (hx : cube x) : cube (tile i x) := by
  intro j
  have h : ((i j).val:ℝ) ≤ (↑(2*B) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (i j).isLt
  have h1 := (hx j).1
  have h2 := (hx j).2
  unfold tile
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem bin (N : ℕ) (x : ℝ) (hx : 0 < x) (he : x < N + (2:ℝ)) :
    ∃ i : Fin (N+1), (i.val:ℝ) < x ∧ x < i.val + (2:ℝ) := by
  induction N with
  | zero => exact ⟨0,by simpa using hx,by simpa using he⟩
  | succ N ih =>
    by_cases h : x < N + (2:ℝ)
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i.castSucc,hi⟩
    exact ⟨Fin.last _,by simp;linarith,he⟩

theorem tiles_cover (B : ℕ) {x : Space p} (hx : cube x) :
    ∃ i : Grid p B, ∃ y, cube y ∧ tile i y = x := by
  let L := (↑(2*B) : ℝ) + 2
  have hL : 0 < L := by unfold L; positivity
  choose i hi he using fun j => bin (2*B) (x j * L)
    (mul_pos (hx j).1 hL) (mul_lt_of_lt_one_left hL (hx j).2)
  refine ⟨i,fun j => (x j * L - (i j).val)/2,fun j => ?_,?_⟩
  · constructor <;> linarith [hi j,he j]
  funext j
  apply (div_eq_iff hL.ne').mpr
  ring

theorem tile_mix (i : Grid p B) (x y : Space p) (t : ℝ) :
    tile i (mix x y t) = mix (tile i x) (tile i y) t := by
  funext j
  simp only [tile,mix]
  ring

theorem small_chart {g : Space p → I → ℝ} (hg : ∀ j, JetBound r B (fun x => g x j))
    (i : Grid p B) : BoundedChart r (g ∘ tile i) := by
  classical
  choose ho D hd he hb using hg
  refine ⟨fun j a x => step B ^ massIndex a * D j a (tile i x),?_,?_,?_⟩
  · intro j a ha x y hx hy t ht
    simp_rw [tile_mix]
    have h := (hd j a ha _ _ (tile_inside i hx) (tile_inside i hy) t ht).const_mul
      (step B ^ massIndex a)
    convert h using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mass_bump,pow_succ]
    have e : tile i y k - tile i x k = step B * (y k - x k) := by
      unfold tile step
      ring
    rw [e]
    ring
  · intro j x
    simp [massIndex,he]
  intro j a ha x hx
  by_cases h : a = 0
  · subst a
    simpa [massIndex,he] using ho j _ (tile_inside i hx)
  have hpos : 0 < massIndex a := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hk)
      (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hp : 0 < step B := by unfold step; positivity
  have hs : step B ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have hB : step B * B ≤ 1 := by
    unfold step
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    push_cast
    linarith
  rw [abs_mul,abs_pow,abs_of_pos hp]
  exact (mul_le_mul ((pow_le_pow_of_le_one hp.le hs hpos).trans_eq (pow_one _))
    (hb j a ha _ (tile_inside i hx)) (abs_nonneg _) hp.le).trans hB
end EAC.ResultI.Count.HP.Geo
end
