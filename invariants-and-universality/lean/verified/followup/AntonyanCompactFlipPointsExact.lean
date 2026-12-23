module
public import AntonyanFixedFlipGroupExact
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Data.Nat.Pairing

@[expose] public section
open Set Function Filter Metric TopologicalSpace
open scoped Topology Classical ENat
universe u
namespace IU.FixedGroupHosts
noncomputable section

structure FlipTag where
  n : ℕ
  i : ℕ
  j : ℕ
  bound : i < n+2

def FlipTag.code (t : FlipTag) : ℕ := Nat.pair t.n (Nat.pair t.i t.j)

theorem flipTag_code_injective : Function.Injective FlipTag.code := by
  rintro ⟨n,i,j,h⟩ ⟨n',i',j',h'⟩ he
  obtain ⟨hn,hij⟩ := Nat.pair_eq_pair.mp he
  obtain ⟨hi,hj⟩ := Nat.pair_eq_pair.mp hij
  change n = n' at hn
  change i = i' at hi
  change j = j' at hj
  subst n'; subst i'; subst j'
  rfl

def FlipTag.horizontal (t : FlipTag) (b : ZMod 2) : unitInterval :=
  ⟨((t.i : ℝ) + if b=0 then 0 else 1)/(t.n+2),by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).mpr
      split_ifs
      · have h : (t.i : ℝ) < (t.n : ℝ)+2 := by exact_mod_cast t.bound
        linarith
      · have h : (t.i : ℝ)+1 ≤ (t.n : ℝ)+2 := by exact_mod_cast t.bound
        simpa using h⟩

theorem flipHorizontal_injective (t : FlipTag) : Function.Injective t.horizontal := by
  intro a b he
  rcases zmod_two_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_zero_or_one b with rfl | rfl <;> try rfl
  all_goals
    have hh : (t.n : ℝ)+2 ≠ 0 := by positivity
    have hv := congrArg Subtype.val he
    simp [FlipTag.horizontal,div_left_inj' hh] at hv

abbrev FlipPoint := unitInterval ⊕ (FlipTag × ZMod 2)

def flipPointEmbed : FlipPoint → unitInterval × ℕ∞
  | .inl x => (x,⊤)
  | .inr (t,b) => (t.horizontal b,t.code)

theorem flipPointEmbed_injective : Function.Injective flipPointEmbed := by
  rintro (x | ⟨t,a⟩) (y | ⟨s,b⟩) h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · exact (ENat.top_ne_natCast _ (congrArg Prod.snd h)).elim
  · exact (ENat.natCast_ne_top _ (congrArg Prod.snd h)).elim
  · have ht : t = s := flipTag_code_injective (WithTop.coe_injective (congrArg Prod.snd h))
    subst s
    have hb : a = b := flipHorizontal_injective t (congrArg Prod.fst h)
    subst b
    rfl

def flipSlice (n : ℕ) : Set unitInterval :=
  {x | ∃ t : FlipTag, t.code = n ∧ ∃ b, t.horizontal b = x}

theorem flipSlice_closed (n : ℕ) : IsClosed (flipSlice n) := by
  by_cases h : ∃ t : FlipTag, t.code = n
  · obtain ⟨t,ht⟩ := h
    have he : flipSlice n = Set.range t.horizontal := by
      ext p
      constructor
      · rintro ⟨s,hs,b,rfl⟩
        have he : s=t := flipTag_code_injective (hs.trans ht.symm)
        subst s
        exact Set.mem_range_self b
      · rintro ⟨b,rfl⟩
        exact ⟨t,ht,b,rfl⟩
    rw [he]
    exact (Set.finite_range _).isClosed
  · have he : flipSlice n = ∅ := by
      ext p
      exact ⟨fun ⟨t,ht,_⟩ => (h ⟨t,ht⟩).elim,False.elim⟩
    rw [he]
    exact isClosed_empty

theorem flipPointRange_closed : IsClosed (Set.range flipPointEmbed) := by
  have he : Set.range flipPointEmbed =
      ⋂ n : ℕ, {p : unitInterval × ℕ∞ | p.2 ≠ (n : ℕ∞) ∨ p.1 ∈ flipSlice n} := by
    ext p
    constructor
    · rintro ⟨(x | ⟨t,b⟩),rfl⟩
      · exact Set.mem_iInter.mpr fun n => Or.inl (by simp [flipPointEmbed])
      · apply Set.mem_iInter.mpr
        intro n
        by_cases h : t.code = n
        · exact Or.inr ⟨t,h,b,rfl⟩
        · exact Or.inl (fun he => h (WithTop.coe_injective he))
    · rintro h
      rcases eq_or_ne p.2 ⊤ with ht | ht
      · exact ⟨Sum.inl p.1,Prod.ext rfl ht.symm⟩
      · obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp ht
        have hp := Set.mem_iInter.mp h n
        rcases hp.resolve_left (fun hh => hh hn.symm) with ⟨t,ht',b,hb⟩
        exact ⟨Sum.inr (t,b),Prod.ext hb ((congrArg (fun n : ℕ => (n : ℕ∞)) ht').trans hn)⟩
  rw [he]
  exact isClosed_iInter fun n =>
    ((ENat.isOpen_singleton (by simp : (n : ℕ∞) ≠ ⊤)).isClosed_compl.preimage continuous_snd).union
      ((flipSlice_closed n).preimage continuous_fst)

instance flipPointTopology : TopologicalSpace FlipPoint :=
  TopologicalSpace.induced flipPointEmbed inferInstance

theorem flipPoint_isEmbedding : Topology.IsEmbedding flipPointEmbed :=
  ⟨⟨rfl⟩,flipPointEmbed_injective⟩

instance flipPointCompact : CompactSpace FlipPoint :=
  (show Topology.IsClosedEmbedding flipPointEmbed from ⟨flipPoint_isEmbedding,flipPointRange_closed⟩).compactSpace

instance flipPointMetrizable : MetrizableSpace FlipPoint :=
  let _ : SecondCountableTopology ℕ∞ := inferInstanceAs (SecondCountableTopology (WithTop ℕ))
  flipPoint_isEmbedding.metrizableSpace

theorem flipPoint_first_continuous : Continuous fun x : FlipPoint => (flipPointEmbed x).1 :=
  continuous_fst.comp flipPoint_isEmbedding.continuous

theorem flipPoint_second_continuous : Continuous fun x : FlipPoint => (flipPointEmbed x).2 :=
  continuous_snd.comp flipPoint_isEmbedding.continuous

private theorem flipBit_ne_next (b : ZMod 2) : b ≠ b + 1 := by decide +revert

private theorem flipBit_eq_of_ne_next (a b : ZMod 2) : a ≠ b+1 → a=b := by decide +revert

theorem flipPoint_pair_open (t : FlipTag) (b : ZMod 2) : IsOpen ({Sum.inr (t,b)} : Set FlipPoint) := by
  have he : ({Sum.inr (t,b)} : Set FlipPoint) =
      (fun x => (flipPointEmbed x).2) ⁻¹' {((t.code : ℕ) : ℕ∞)} ∩
      (fun x => (flipPointEmbed x).1) ⁻¹' {t.horizontal (b+1)}ᶜ := by
    ext p
    cases p with
    | inl x => simp [flipPointEmbed]
    | inr z =>
      rcases z with ⟨s,a⟩
      change Sum.inr (s,a) = Sum.inr (t,b) ↔ _ ∧ _
      simp only [flipPointEmbed,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_compl_iff,Sum.inr.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,fun h => flipBit_ne_next _ (flipHorizontal_injective _ h)⟩
      · rintro ⟨h,h'⟩
        have hst := flipTag_code_injective (WithTop.coe_injective h)
        subst s
        exact ⟨rfl,flipBit_eq_of_ne_next _ _ (fun hh => h' (congrArg t.horizontal hh))⟩
  rw [he]
  exact ((ENat.isOpen_singleton (by simp)).preimage flipPoint_second_continuous).inter
    (isClosed_singleton.isOpen_compl.preimage flipPoint_first_continuous)

theorem flipPoint_pair_tendsto (n i : ℕ) (h : i < n+2) (b : ZMod 2) :
    Tendsto (fun j => Sum.inr (⟨n,i,j,h⟩,b)) atTop
      (𝓝 (Sum.inl ((⟨n,i,0,h⟩ : FlipTag).horizontal b) : FlipPoint)) := by
  apply flipPoint_isEmbedding.toIsInducing.tendsto_nhds_iff.mpr
  apply Tendsto.prodMk_nhds
  · exact tendsto_const_nhds
  · change Tendsto (fun j => (Nat.pair n (Nat.pair i j) : ℕ∞)) atTop (𝓝 ⊤)
    apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
    intro m
    filter_upwards [eventually_ge_atTop (m+1)] with j hj
    exact_mod_cast (show m < Nat.pair n (Nat.pair i j) from
      (Nat.lt_of_succ_le hj).trans_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))

#print axioms flipPointCompact
#print axioms flipPoint_pair_tendsto
end
end IU.FixedGroupHosts
