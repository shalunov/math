module
public import AntonyanCompactFlipPointsExact

@[expose] public section
open Set Function Filter Metric
open scoped Topology Classical ENat
namespace IU.FixedGroupHosts
noncomputable section

def FlipTag.index (t : FlipTag) : ℕ := Nat.pair t.i t.j

def rawFlipAction (f : ℕ → ℕ) (g : FlipGroup) : FlipPoint → FlipPoint
  | .inl x => .inl x
  | .inr (t,b) => .inr (t,b + g (f t.n) t.index)

theorem rawFlipAction_height (f : ℕ → ℕ) (g : FlipGroup) (p : FlipPoint) :
    (flipPointEmbed (rawFlipAction f g p)).2 = (flipPointEmbed p).2 := by
  rcases p with _ | ⟨_,_⟩ <;> rfl

theorem flipHorizontal_disp (t : FlipTag) (a b : ZMod 2) :
    dist (t.horizontal a) (t.horizontal b) ≤ 1/((t.n : ℝ)+2) := by
  change |((t.i : ℝ) + if a=0 then 0 else 1)/(t.n+2) -
    ((t.i : ℝ) + if b=0 then 0 else 1)/(t.n+2)| ≤ _
  have hD : 0 < (t.n : ℝ)+2 := by positivity
  rw [← sub_div, abs_div, abs_of_pos hD]
  apply (div_le_div_iff_of_pos_right hD).mpr
  split_ifs <;> ring_nf <;> norm_num

theorem tending_flip_mesh : Tendsto (fun n : ℕ => (1 : ℝ)/(n+2)) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    ((tendsto_add_atTop_iff_nat 1).mpr tendsto_id)
  refine ht.congr fun n => ?_
  change (1 : ℝ)/(((n+1 : ℕ) : ℝ)+1) = 1/(n+2)
  rw [Nat.cast_add,Nat.cast_one]
  ring

theorem height_large_excludes_low_flip (f : ℕ → ℕ) (g : FlipGroup) (N : ℕ) :
    ∃ B : ℕ, ∀ t : FlipTag, t.n < N → B < t.code → g (f t.n) t.index = 0 := by
  let E := (Finset.range N).biUnion (fun n => (g (f n)).support.image (Nat.pair n))
  refine ⟨E.sup id,?_⟩
  intro t hN hB
  by_contra hh
  have h : t.code ∈ E := Finset.mem_biUnion.mpr ⟨t.n,Finset.mem_range.mpr hN,
    Finset.mem_image.mpr ⟨t.index,Finsupp.mem_support_iff.mpr hh,rfl⟩⟩
  exact hB.not_ge (Finset.le_sup (f := id) h)

theorem rawFlipAction_first_continuous (f : ℕ → ℕ) :
    Continuous fun p : FlipGroup × FlipPoint => (flipPointEmbed (rawFlipAction f p.1 p.2)).1 := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,p⟩
  cases p with
  | inr v =>
    rcases v with ⟨t,b⟩
    have hs : ∀ᶠ p : FlipGroup × FlipPoint in 𝓝 (g,Sum.inr (t,b)), p.2 = Sum.inr (t,b) :=
      (continuous_snd : Continuous (Prod.snd : FlipGroup × FlipPoint → FlipPoint)).continuousAt.eventually
        ((flipPoint_pair_open t b).mem_nhds (Set.mem_singleton _))
    have hc : Continuous fun p : FlipGroup × FlipPoint => p.1 (f t.n) :=
      (continuous_apply _).comp continuous_fst
    have hg : ∀ᶠ p : FlipGroup × FlipPoint in 𝓝 (g,Sum.inr (t,b)), p.1 (f t.n) = g (f t.n) :=
      (hc.continuousAt (x := (g,Sum.inr (t,b)))).eventually
        ((isOpen_discrete {g (f t.n)}).mem_nhds (Set.mem_singleton _))
    apply tendsto_const_nhds.congr'
    filter_upwards [hs,hg] with p hp hp'
    change (t.horizontal (b + g (f t.n) t.index)) = (flipPointEmbed (rawFlipAction f p.1 p.2)).1
    rw [hp,rawFlipAction,hp']
    rfl
  | inl x =>
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := tending_flip_mesh.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    obtain ⟨B,hB⟩ := height_large_excludes_low_flip f g N
    have ht : ∀ᶠ p : FlipGroup × FlipPoint in 𝓝 (g,Sum.inl x),
        (B : ℕ∞) < (flipPointEmbed p.2).2 :=
      (flipPoint_second_continuous.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds (ENat.natCast_lt_top B))
    have hg : ∀ᶠ p : FlipGroup × FlipPoint in 𝓝 (g,Sum.inl x),
        ∀ n ∈ Finset.range N, p.1 (f n) = g (f n) := by
      apply (eventually_all_finset _).mpr
      intro n _
      have hc : Continuous fun p : FlipGroup × FlipPoint => p.1 (f n) :=
        (continuous_apply _).comp continuous_fst
      exact (hc.continuousAt (x := (g,Sum.inl x))).eventually
        ((isOpen_discrete {g (f n)}).mem_nhds (Set.mem_singleton _))
    have hx : ∀ᶠ p : FlipGroup × FlipPoint in 𝓝 (g,Sum.inl x),
        dist (flipPointEmbed p.2).1 x < ε/2 :=
      Metric.tendsto_nhds.mp (flipPoint_first_continuous.comp continuous_snd).continuousAt _ (half_pos hε)
    filter_upwards [ht,hg,hx] with p htp hgp hxp
    change dist (flipPointEmbed (rawFlipAction f p.1 p.2)).1 x < ε
    have hd : dist (flipPointEmbed (rawFlipAction f p.1 p.2)).1 (flipPointEmbed p.2).1 < ε/2 := by
      rcases p with ⟨g',z⟩
      cases z with
      | inl _ => simpa [rawFlipAction] using half_pos hε
      | inr v =>
        rcases v with ⟨t,b⟩
        by_cases hlt : t.n < N
        · have hgt : B < t.code := ENat.natCast_lt_natCast.mp htp
          have heq := hgp t.n (Finset.mem_range.mpr hlt)
          change g' (f t.n) = g (f t.n) at heq
          simp only [rawFlipAction,flipPointEmbed,heq,hB t hlt hgt,add_zero,dist_self]
          exact half_pos hε
        · exact (flipHorizontal_disp _ _ _).trans_lt (hN t.n (Nat.le_of_not_gt hlt))
    linarith [dist_triangle (flipPointEmbed (rawFlipAction f p.1 p.2)).1 (flipPointEmbed p.2).1 x]

def compactFlipAction (f : ℕ → ℕ) : FixedAction FlipPoint where
  act := rawFlipAction f
  continuity := by
    apply flipPoint_isEmbedding.toIsInducing.continuous_iff.mpr
    have h : Continuous fun p : FlipGroup × FlipPoint => (flipPointEmbed p.2).2 :=
      flipPoint_second_continuous.comp continuous_snd
    have h' : Continuous fun p : FlipGroup × FlipPoint => (flipPointEmbed (rawFlipAction f p.1 p.2)).2 := by
      simpa only [rawFlipAction_height] using h
    exact (rawFlipAction_first_continuous f).prodMk h'
  zero_act := by rintro (_ | ⟨_,_⟩) <;> simp [rawFlipAction]
  add_act := by
    rintro g h (_ | ⟨t,b⟩)
    · rfl
    · change Sum.inr (t,b + (g (f t.n) t.index + h (f t.n) t.index)) =
        Sum.inr (t,b + h (f t.n) t.index + g (f t.n) t.index)
      rw [add_comm (g (f t.n) t.index) (h (f t.n) t.index),← add_assoc]

def tapFlip (f : ℕ → ℕ) (t : FlipTag) : FlipGroup :=
  Pi.single (f t.n) (Finsupp.single t.index 1)

theorem tapFlip_tail (f : ℕ → ℕ) (t : FlipTag) {m : ℕ} (ht : m ≤ f t.n) :
    tailGroup m (tapFlip f t) := by
  intro n hn
  have hne : n ≠ f t.n := ((Nat.lt_of_lt_of_le hn ht).ne)
  simp [tapFlip,Pi.single_eq_of_ne hne]

theorem tapFlip_swaps (f : ℕ → ℕ) (t : FlipTag) :
    (compactFlipAction f).act (tapFlip f t) (Sum.inr (t,0)) = Sum.inr (t,1) := by
  simp [compactFlipAction,rawFlipAction,tapFlip]

#print axioms compactFlipAction
#print axioms tapFlip_swaps
end
end IU.FixedGroupHosts
