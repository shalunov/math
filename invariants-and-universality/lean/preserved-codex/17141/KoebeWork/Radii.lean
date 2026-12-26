import KoebeWork.Geometry
import KoebeWork.FullBound
import KoebeWork.Balance

/-! Realizing the prescribed angle sums by positive radii.
At a limiting vector only faces completely in the positive support can
contribute a positive angle sum. The signed outer triangle costs π/3 for
each of its vertices in the support. -/

namespace PlanarHost.PackingData
open Finset SimpleGraph Real Filter Topology
open scoped Classical
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V} (P : PackingData G a b c)
variable [Fintype V]

omit [Fintype V] in
private theorem beta_cont {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) (d : G.Dart)
    (hp : 0 < r d.fst) : ContinuousAt (fun u => P.beta u d) r := by
  unfold beta
  by_cases h : P.face d = P.face P.outside
  · simp only [h, ↓reduceIte]
    exact continuousAt_const
  simp only [h, ↓reduceIte, alpha]
  exact continuousAt_cornerAngle (continuous_apply _).continuousAt
    (continuous_apply _).continuousAt (continuous_apply _).continuousAt hp (hr _) (hr _)

private theorem error_cont {r : V → ℝ} (hr : ∀ i, 0 ≤ r i) (i : V)
    (hp : 0 < r i) : ContinuousAt (fun u => P.error u i) r := by
  unfold error
  refine ContinuousAt.sub ?_ continuousAt_const
  change Tendsto _ (𝓝 r) (𝓝 (∑ d ∈ star (G:=G) i, P.beta r d))
  apply tendsto_finsetSum
  intro d hd
  exact (P.beta_cont hr d ((mem_star.mp hd).symm ▸ hp)).tendsto

private theorem error_scale (r : V → ℝ) (hr : ∀ i, 0 < r i) (t : ℝ) (ht : 0 < t) :
    P.error (fun i => t * r i) = P.error r := by
  funext i
  unfold error
  congr 1
  apply sum_congr rfl
  intro d _
  simp only [beta, alpha, cornerAngle_scale (hr _) (hr _) (hr _) ht]

private theorem error_mono (r s : V → ℝ) (hr : ∀ i, 0 < r i)
    (hrs : ∀ i, r i ≤ s i) (i : V) (hi : r i = s i) :
    P.error r i ≤ P.error s i := by
  unfold error
  refine sub_le_sub ?_ le_rfl
  apply sum_le_sum
  intro d hd
  unfold beta
  split
  · exact le_rfl
  unfold alpha
  rw [mem_star.mp hd, hi]
  have hsi := (hr i).trans_le (hrs i)
  have hsj := (hr d.snd).trans_le (hrs d.snd)
  calc
    _ ≤ cornerAngle (s i) (s d.snd) (r (P.rot d).snd) := by
      rcases (hrs d.snd).eq_or_lt with he|hl
      · rw [he]
      · exact (cornerAngle_strictMono_left hsi (hr _) hl (hr _)).le
    _ ≤ _ := by
      rcases (hrs (P.rot d).snd).eq_or_lt with he|hl
      · rw [he]
      · exact (cornerAngle_strictMono_right hsi hsj (hr _) hl).le

omit [Fintype V] in
private theorem boundary_count (s : Finset V) :
    ((s.filter P.Boundary).card : ℝ) =
      (if a ∈ s then (1:ℝ) else 0) + (if b ∈ s then (1:ℝ) else 0) +
        (if c ∈ s then (1:ℝ) else 0) := by
  have ab := (P.edge _ _ _ P.outer).ne
  have bc := (P.edge _ _ _ (P.cyclic _ _ _ P.outer)).ne
  have ca := (P.edge _ _ _ (P.cyclic _ _ _ (P.cyclic _ _ _ P.outer))).ne
  calc
    _ = ∑ i ∈ s, if P.Boundary i then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ i ∈ s, ((if i = a then (1:ℝ) else 0) + (if i = b then (1:ℝ) else 0) +
        (if i = c then (1:ℝ) else 0)) := by
      apply sum_congr rfl
      intro i _
      unfold Boundary
      split_ifs <;> norm_num <;> grind
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq']

omit [Fintype V] in
private theorem sum_goals (s : Finset V) :
    ∑ i ∈ s, P.goal i = (s.card : ℝ) * (2*π) - (s.filter P.Boundary).card * (2*π) := by
  calc
    _ = ∑ i ∈ s, (2*π - if P.Boundary i then 2*π else 0) := by
      apply sum_congr rfl
      intro i _
      unfold goal
      split <;> simp
    _ = _ := by rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

private def contribution (s : Finset V) (r : V → ℝ) (d : G.Dart) :=
  if d.fst ∈ s then P.beta r d else 0

private theorem sum_stars (s : Finset V) (r : V → ℝ) :
    ∑ i ∈ s, ∑ d ∈ star (G:=G) i, P.beta r d = ∑ d, P.contribution s r d := by
  simp only [star, sum_filter, contribution]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  exact sum_ite_eq s d.fst (fun _ => P.beta r d)

/-- Signed sum of the corners at supported vertices of one face. -/
private theorem face_sum_supported (s : Finset V) (r : V → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, i ∈ s ↔ 0 < r i) (f : P.Face) :
    ∑ d ∈ univ.filter (fun d => P.face d = f), P.contribution s r d =
      (if P.Full s f then π else 0) -
      if P.face P.outside = f then
        (if P.Full s (P.face P.outside) then π else 0) +
          (s.filter P.Boundary).card * (π/3) else 0 := by
  have fibre (d : G.Dart) :
      ∑ e ∈ univ.filter (fun e => P.face e = P.face d), P.contribution s r e =
      P.contribution s r d + P.contribution s r (P.rot d) +
        P.contribution s r (P.rot (P.rot d)) := by
    have he : univ.filter (fun e => P.face e = P.face d) =
        {d, P.rot d, P.rot (P.rot d)} := by
      ext e
      simp [P.face_eq_iff]
    rw [he, sum_insert, sum_insert, sum_singleton, add_assoc]
    · exact notMem_singleton.mpr (P.rot_ne (P.rot d)).symm
    · simp [Ne.symm (P.rot_ne d), Ne.symm (P.rot_two_ne d)]
  by_cases hout : P.face P.outside = f
  · subst f
    rw [fibre, P.boundary_count]
    simp only [contribution, beta, face_rot, outside_fst, rot_fst, outside_snd, outside_rot,
      ↓reduceIte]
    split_ifs <;> ring
  rw [ite_eq_right hout, sub_zero]
  obtain ⟨d,rfl⟩ := P.face_surjective f
  by_cases full : P.Full s (P.face d)
  · obtain ⟨h₁,h₂,h₃⟩ := (P.full_iff s d).mp full
    rw [fibre]
    simp only [contribution, beta, alpha, face_rot, Ne.symm hout, full, rot_fst, rot_two_snd,
      rot_three, h₁,h₂,h₃, ↓reduceIte]
    exact cornerAngle_sum ((hs _).mp h₁) ((hs _).mp h₂) ((hs _).mp h₃)
  rw [ite_eq_right full]
  apply sum_eq_zero
  intro e he
  have heu := (mem_filter.mp he).2
  have ne : P.face e ≠ P.face P.outside := by rw [heu]; exact Ne.symm hout
  unfold contribution
  split
  · rename_i hi
    rw [beta, ite_eq_right ne]
    have h0 (i : V) (h : i ∉ s) : r i = 0 :=
      le_antisymm (le_of_not_gt (mt (hs i).mpr h)) (hr i)
    have bad : e.snd ∉ s ∨ (P.rot e).snd ∉ s := by
      by_contra! hin
      exact full (heu ▸ (P.full_iff s e).mpr ⟨hi,hin⟩)
    rcases bad with h | h <;> simp [alpha, cornerAngle, h0 _ h]
  · rfl

/-- On the support, the total error is a combinatorial count times π. -/
theorem support_error (s : Finset V) (r : V → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, i ∈ s ↔ 0 < r i) :
    ∑ i ∈ s, P.error r i =
      ((Nat.card {f : P.Face // P.Full s f} : ℝ) -
        (if P.Full s (P.face P.outside) then 1 else 0) - 2 * s.card +
        (5/3) * (s.filter P.Boundary).card) * π := by
  let := Fintype.ofFinite P.Face
  unfold error
  rw [sum_sub_distrib, P.sum_stars, P.sum_goals, ← sum_fiberwise univ P.face]
  simp_rw [P.face_sum_supported s r hr hs]
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, sum_ite_eq,
    ite_eq_left (mem_univ _), Nat.card_eq_fintype_card, Fintype.card_subtype]
  split <;> ring

theorem error_zero (r : V → ℝ) (hr : ∀ i, 0 < r i) : ∑ i, P.error r i = 0 := by
  rw [P.support_error univ r (fun i => (hr i).le) (fun i => iff_of_true (mem_univ i) (hr i))]
  have hall (f : P.Face) : P.Full univ f := fun _ _ => mem_univ _
  have hcard : Nat.card {f : P.Face // P.Full univ f} = Nat.card P.Face :=
    Nat.card_congr (Equiv.subtypeUnivEquiv hall)
  have hc : (Nat.card P.Face : ℝ) + 4 = 2 * Fintype.card V := by
    have h₁ := P.eulerFaces
    have h₂ := P.euler
    rw [Nat.card_eq_fintype_card (α := V)] at h₁ h₂
    exact_mod_cast (show Nat.card P.Face + 4 = 2 * Fintype.card V by omega)
  rw [hcard, ite_eq_left (hall _), card_univ, P.boundary_count]
  simp only [mem_univ, ↓reduceIte]
  exact mul_eq_zero.mpr (Or.inl (by linarith only [hc]))

omit [Fintype V] in
private theorem full_card (s : Finset V) (f : P.Face) (h : P.Full s f) : 3 ≤ s.card := by
  obtain ⟨d,rfl⟩ := P.face_surjective f
  obtain ⟨h₁,h₂,h₃⟩ := (P.full_iff s d).mp h
  have ht : ({d.fst, d.snd, (P.rot d).snd} : Finset V).card = 3 := by
    refine card_eq_three.mpr ⟨_, _, _, d.fst_ne_snd, ?_, (P.rot d).fst_ne_snd, rfl⟩
    have hne := (P.rot (P.rot d)).snd_ne_fst
    rwa [P.rot_two_snd] at hne
  rw [← ht]
  exact card_le_card (insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)))

theorem support_error_neg (s : Finset V) (r : V → ℝ)
    (hne : s.Nonempty) (hp : s ≠ univ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, i ∈ s ↔ 0 < r i) :
    ∑ i ∈ s, P.error r i < 0 := by
  rw [P.support_error s r hr hs]
  refine mul_neg_of_neg_of_pos ?_ pi_pos
  by_cases h : 3 ≤ s.card
  · have hproper : ∃ x : V, x ∉ s := by
      by_contra! hall
      exact hp (eq_univ_of_forall hall)
    have hc : (Nat.card {f : P.Face // P.Full s f} : ℝ) + 5 ≤ 2 * s.card := by
      exact_mod_cast P.full_bound s h hproper
    rw [P.boundary_count, P.full_iff]
    simp only [outside_fst, outside_snd, outside_rot]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc' : c ∈ s <;>
      simp only [ha, hb, hc', and_true, and_false, ↓reduceIte] <;>
      linarith only [hc]
  · have hempty : IsEmpty {f : P.Face // P.Full s f} :=
      ⟨fun f => h (P.full_card s f.val f.property)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, ite_eq_right (mt (P.full_card s _) h)]
    have hle : ((s.filter P.Boundary).card : ℝ) ≤ s.card :=
      Nat.cast_le.mpr (card_filter_le _ _)
    have hpos : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hne
    linarith only [hle,hpos]

/-- Positive radii with exactly the requested angle sums at every vertex. -/
theorem solveRadii : ∃ r, P.Balanced r := by
  let : Nonempty V := ⟨a⟩
  refine balance P.error ?_ P.error_zero P.error_scale P.error_mono ?_
  · intro r hr
    exact continuousAt_pi.mpr fun i => P.error_cont (fun j => (hr j).le) i (hr i)
  · intro r s hne hp hr hs a' _ hlim
    refine ⟨_, P.support_error_neg s r hne hp hr hs, ?_⟩
    apply tendsto_finsetSum
    intro i hi
    exact (P.error_cont hr i ((hs i).mp hi)).tendsto.comp hlim

end
end PlanarHost.PackingData
