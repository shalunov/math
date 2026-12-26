import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Order.Filter.CountableInter

/-! Carlson §3 at ρ = ω₁, λ ≤ ω₁, κ = ω₂, for the club filter.
The continuum assumption here is on the ground side. -/
open Set Filter Cardinal Order
namespace IU11121.Carlson
variable {K I : Type} [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]

theorem small_sequences (size : #K = ℵ_ 2) (ch : (𝔠 : Cardinal.{0}) = ℵ_ 1)
    (hi : #I ≤ ℵ_ 1) (b : K) : #(ℕ → I × Iic b) < cof K := by
  have lt : (ℵ_ 1 : Cardinal.{0}) < ℵ_ 2 := aleph_lt_aleph.mpr one_lt_two
  have l := mk_Iic_lt b ord_cardinalMk
    (show ℵ₀ ≤ #K from (aleph0_lt_aleph_one.trans lt).le.trans_eq size.symm)
  rw [size,show (ℵ_ 2 : Cardinal.{0}) = succ (ℵ_ 1) from by rw [succ_aleph,one_add_one_eq_two],lt_succ_iff] at l
  rw [cof_eq_cardinalMk,size,mk_arrow,mk_prod]
  simp only [lift_id,mk_nat]
  refine lt_of_le_of_lt (power_le_power_right (mul_le_of_le aleph0_lt_aleph_one.le hi l)) ?_
  rw [← ch,continuum_power_aleph0,ch]
  exact lt

omit [WellFoundedLT K] [IsRegularCardinalOrder K] in
theorem bounded_read {a : K} (large : ℵ₀ < cof (Iio a)) (g : ℕ → K)
    (less : ∀ n, g n < a) : ∃ b, b < a ∧ ∀ n, g n ≤ b := by
  let h : ℕ → Iio a := fun n => ⟨g n,less n⟩
  have no : ¬ IsCofinal (range h) := fun yes =>
    large.not_ge ((cof_le yes).trans (le_aleph0_iff_set_countable.mpr (countable_range _)))
  obtain ⟨b,hb⟩ := not_isCofinal_iff.mp no
  exact ⟨b,b.property,fun n => (show h n < b from hb _ ⟨n,rfl⟩).le⟩

def fiber (S : Set K) (f : I → K → K) (a : K) (u : Set I) :=
  {b | b ∈ S ∧ ∀ i ∈ u, f i b = f i a}

theorem good_column (size : #K = ℵ_ 2) (ch : (𝔠 : Cardinal.{0}) = ℵ_ 1)
    (hi : #I ≤ ℵ_ 1) (S : Set K) (stat : IsStationary S)
    (large : ∀ a ∈ S, ℵ₀ < cof (Iio a)) (f : I → K → K)
    (reg : ∀ i a, a ∈ S → f i a < a) :
    ∃ a ∈ S, ∀ u : Set I, u.Countable → IsStationary (fiber S f a u) := by
  classical
  by_contra bad
  have fail (a : S) : ∃ v : ℕ → I, ¬ IsStationary (fiber S f a (range v)) := by
    have no : ¬ ∀ u : Set I, u.Countable → IsStationary (fiber S f a u) :=
      fun p => bad ⟨a,a.property,p⟩
    push Not at no
    obtain ⟨u,c,d⟩ := no
    have ne : u.Nonempty := by
      by_contra z
      rw [not_nonempty_iff_eq_empty.mp z] at d
      exact d (stat.mono fun _ hx => ⟨hx,by simp⟩)
    obtain ⟨v,rfl⟩ := c.exists_eq_range ne
    exact ⟨v,d⟩
  choose v hv using fail
  choose bound hb h using fun a : S => bounded_read (large a a.property)
    (fun n => f (v a n) a) (fun n => reg _ _ a.property)
  let g (a : K) := if ha : a ∈ S then bound ⟨a,ha⟩ else a
  have hg : ∀ a ∈ S, g a < a := fun a ha => by simpa [g,ha] using hb ⟨a,ha⟩
  have hK : cof K ≠ ℵ₀ := by
    rw [cof_eq_cardinalMk,size]
    exact (aleph0_lt_aleph_one.trans (aleph_lt_aleph.mpr one_lt_two)).ne'
  obtain ⟨b,sb⟩ := exists_isStationary_preimage_singleton hK stat hg
  let cell (r : ℕ → I × Iic b) := {a | ∃ ha : a ∈ S, ∀ n,
    v ⟨a,ha⟩ n = (r n).1 ∧ f (v ⟨a,ha⟩ n) a = (r n).2.val}
  have cover : IsStationary (⋃ r, cell r) := by
    apply sb.mono
    rintro a ⟨ha,e⟩
    have eq : bound ⟨a,ha⟩ = b := by simpa only [mem_preimage,mem_singleton_iff,g,dite_eq_left ha] using e
    exact mem_iUnion.mpr ⟨fun n => (v ⟨a,ha⟩ n,⟨_,(h ⟨a,ha⟩ n).trans_eq eq⟩),
      ha,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨r,s⟩ := (isStationary_iUnion_iff hK
    (by simpa using small_sequences size ch hi b : lift.{0} #(ℕ → I × Iic b) < lift.{0} (cof K))).mp cover
  obtain ⟨a,ha,u⟩ := s.nonempty
  apply hv ⟨a,ha⟩
  apply s.mono
  rintro y ⟨hy,w⟩
  refine ⟨hy,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [(u n).2,show v ⟨a,ha⟩ n = v ⟨y,hy⟩ n from (u n).1.trans (w n).1.symm]
  exact (w n).2


theorem carlson_filter (size : #K = ℵ_ 2) (ch : (𝔠 : Cardinal.{0}) = ℵ_ 1)
    (hi : #I ≤ ℵ_ 1) (S : Set K) (stat : IsStationary S)
    (large : ∀ a ∈ S, ℵ₀ < cof (Iio a)) (f : I → K → K)
    (reg : ∀ i a, a ∈ S → f i a < a) :
    ∃ (a : K) (L : Filter K), a ∈ S ∧ L.NeBot ∧ CountableInterFilter L ∧
      (∀ c, IsClub c → c ∈ L) ∧ ∀ u : Set I, u.Countable → fiber S f a u ∈ L := by
  obtain ⟨a,ha,good⟩ := good_column size ch hi S stat large f reg
  let A : Set (Set K) := {t | ∃ c, IsClub c ∧ ∃ u, u.Countable ∧ fiber S f a u ∩ c ⊆ t}
  have hK : cof K ≠ ℵ₀ := by
    rw [cof_eq_cardinalMk,size]
    exact (aleph0_lt_aleph_one.trans (aleph_lt_aleph.mpr one_lt_two)).ne'
  have mono : ∀ s t : Set K, s ∈ A → s ⊆ t → t ∈ A := by
    rintro s t ⟨c,hc,u,hu,h⟩ st
    exact ⟨c,hc,u,hu,h.trans st⟩
  have inter : ∀ T : Set (Set K), T.Countable → T ⊆ A → ⋂₀ T ∈ A := by
    intro T ct sub
    have : Countable T := ct
    choose c hc u hu h using fun t : T => show ∃ c, IsClub c ∧ ∃ u, u.Countable ∧
        fiber S f a u ∩ c ⊆ t.val from sub t.property
    refine ⟨⋂ i, c i, IsClub.iInter_of_countable hK hc,⋃ i, u i,countable_iUnion hu,?_⟩
    rintro b ⟨⟨hb,w⟩,z⟩
    apply mem_sInter.mpr
    intro t ht
    exact h ⟨t,ht⟩ ⟨⟨hb,fun i hi' => w i (mem_iUnion.mpr ⟨⟨t,ht⟩,hi'⟩)⟩,
      mem_iInter.mp z ⟨t,ht⟩⟩
  let L := Filter.ofCountableInter A inter mono
  have ne : L.NeBot := by
    refine ⟨fun e => ?_⟩
    have m : (∅ : Set K) ∈ L := by rw [e]; exact mem_bot
    obtain ⟨c,hc,u,hu,h⟩ := (show (∅ : Set K) ∈ A from m)
    exact ((good u hu hc).mono h).ne_empty rfl
  refine ⟨a,L,ha,ne,by unfold L; infer_instance,?_,?_⟩
  · exact fun c hc => ⟨c,hc,∅,countable_empty,inter_subset_right⟩
  · exact fun u hu => ⟨univ,IsClub.univ,u,hu,inter_subset_left⟩

#print axioms carlson_filter
end IU11121.Carlson

