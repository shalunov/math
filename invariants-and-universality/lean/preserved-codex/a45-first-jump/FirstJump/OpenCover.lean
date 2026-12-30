import JPCube
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! §6.3. The strips and estimates are fixed before the input.
Only positive strict lower cuts of observations are available to the machine. -/
open Set
open InvariantsUniversality.JPCube (Cantor exists_prefix)
namespace FirstJump.Recovery
noncomputable section
open scoped Classical

/-- The first index holds the strip and outer cylinder. The second packs
the level and the entire finite selector, including its lengths. -/
structure Estimates where
  strip : ℕ → Set Cantor
  closed : ∀ p, IsClosed (strip p)
  score : ℕ → ℕ → Cantor × Cantor → ℝ
  cont : ∀ p j, ContinuousOn (score p j) (Prod.snd ⁻¹' strip p)
  nonneg : ∀ p j x w, w ∈ strip p → 0 ≤ score p j (x,w)

def cut (k : ℕ) : ℝ :=
  (k.unpair.2.unpair.1 : ℝ) / (k.unpair.2.unpair.2 + 1 : ℝ)

def trace (O : ℕ → ℝ) : Set ℕ := {k | cut k + 1/10 < O k.unpair.1}

theorem cut_between {s t : ℝ} (hs : 0 ≤ s) (h : s < t) (j : ℕ) :
    ∃ k, k.unpair.1 = j ∧ s < cut k ∧ cut k < t := by
  obtain ⟨b,hb⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  have pos : 0 < (b : ℝ) + 1 := by positivity
  let a := ⌊s * (b + 1 : ℝ)⌋₊
  refine ⟨Nat.pair j (Nat.pair (a+1) b), by simp, ?_⟩
  simp only [cut, Nat.unpair_pair, Nat.cast_add, Nat.cast_one]
  rw [lt_div_iff₀ pos, div_lt_iff₀ pos]
  refine ⟨Nat.lt_floor_add_one _, ?_⟩
  have le : (a : ℝ) ≤ s * (b + 1 : ℝ) := Nat.floor_le (mul_nonneg hs pos.le)
  have m := (div_lt_iff₀ pos).mp hb
  rw [sub_mul] at m
  linarith

namespace Estimates
variable (A : Estimates)

def below (p k : ℕ) : Set (Cantor × Cantor) :=
  {u | u.2 ∈ A.strip p ∧ cut k ≤ A.score p k.unpair.1 u}ᶜ

theorem below_open (p k : ℕ) : IsOpen (A.below p k) :=
  (((A.closed p).preimage continuous_snd).isClosed_le
    (continuousOn_const (c := cut k)) (A.cont p k.unpair.1)).isOpen_compl

def candidates (p : ℕ) (x : Cantor) (O : ℕ → ℝ) : Set Cantor :=
  {w | w ∈ A.strip p ∧ ∀ j, O j ≤ A.score p j (x,w) + 1/10}

theorem exclusion {p : ℕ} {x w : Cantor} {O : ℕ → ℝ} (hw : w ∈ A.strip p) :
    w ∉ A.candidates p x O ↔ ∃ k ∈ trace O, (x,w) ∈ A.below p k := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := not_forall.mp (fun g => h ⟨hw,g⟩)
    obtain ⟨k,e,u,v⟩ := cut_between (t := O j - 1/10) (A.nonneg p j x w hw)
      (by linarith [lt_of_not_ge hj]) j
    refine ⟨k, ?_, ?_⟩
    · change cut k + 1/10 < O k.unpair.1
      rw [e]
      linarith
    · intro b
      exact u.not_ge (by rw [← e]; exact b.2)
  rintro ⟨k,hk,r⟩ ⟨_,g⟩
  have l : A.score p k.unpair.1 (x,w) < cut k := lt_of_not_ge (fun h => r ⟨hw,h⟩)
  exact (show cut k + 1/10 < O _ from hk).not_ge ((g _).trans (add_le_add_left l.le _))

theorem singleton {p : ℕ} {x z : Cantor} {O : ℕ → ℝ}
    (hz : z ∈ A.strip p)
    (bound : ∀ j, O j ≤ A.score p j (x,z) + 2/100)
    (matchAt : ℕ → ℕ → Prop)
    (hit : ∀ n, ∃ j, matchAt n j ∧ 9/10 < O j)
    (separate : ∀ w ∈ A.strip p, w ≠ z →
      ∃ n, ∀ j, matchAt n j → A.score p j (x,w) < 1/10) :
    A.candidates p x O = {z} := by
  ext w
  constructor
  · rintro ⟨hw,t⟩
    change w = z
    by_contra h
    obtain ⟨n,u⟩ := separate w hw h
    obtain ⟨j,g,v⟩ := hit n
    linarith [t j, u j g]
  · rintro rfl
    exact ⟨hz,fun j => by linarith [bound j]⟩

theorem closed_candidates (p : ℕ) (x : Cantor) (O : ℕ → ℝ) :
    IsClosed (A.candidates p x O) := by
  have e : A.candidates p x O =
      A.strip p ∩ (Prod.mk x ⁻¹' (⋃ k ∈ trace O, A.below p k))ᶜ := by
    ext w
    constructor
    · intro h
      refine ⟨h.1,fun u => ?_⟩
      obtain ⟨k,hk,v⟩ := mem_iUnion₂.mp u
      exact (A.exclusion h.1).mpr ⟨k,hk,v⟩ h
    rintro ⟨hw,u⟩
    by_contra h
    obtain ⟨k,hk,v⟩ := (A.exclusion hw).mp h
    exact u (mem_iUnion₂.mpr ⟨k,hk,v⟩)
  rw [e]
  exact (A.closed p).inter ((isOpen_biUnion fun k _ => A.below_open p k).preimage
    (continuous_const.prodMk continuous_id)).isClosed_compl

/-- The first finite witness is a prefix length in x. The second is a
finite set of positive observation comparisons. -/
theorem finite_cover {p : ℕ} {x : Cantor} {O : ℕ → ℝ} {B : Set Cantor} (hB : IsClosed B)
    (h : ∀ w ∈ B, w ∉ A.candidates p x O) :
    ∃ n : ℕ, ∃ D : Finset ℕ, (D : Set ℕ) ⊆ trace O ∧
      ∀ y ∈ PiNat.cylinder x n, ∀ w ∈ (A.strip p ∩ B),
        ∃ k ∈ D, (y,w) ∈ A.below p k := by
  have cov : ({x} : Set Cantor) ×ˢ (A.strip p ∩ B) ⊆ ⋃ k ∈ trace O, A.below p k := by
    rintro ⟨y,w⟩ ⟨(e : y = x),hw,hv⟩
    subst y
    obtain ⟨k,l,m⟩ := (A.exclusion hw).mp (h w hv)
    exact mem_iUnion₂.mpr ⟨k,l,m⟩
  have hc := ((A.closed p).inter hB).isCompact
  obtain ⟨D,sub,fin,u⟩ := (isCompact_singleton.prod hc).elim_finite_subcover_image
    (fun k _ => A.below_open p k) cov
  obtain ⟨U,V,ou,_,xu,wv,uv⟩ := generalized_tube_lemma isCompact_singleton hc
    (isOpen_biUnion fun k _ => A.below_open p k) u
  obtain ⟨n,_,hn⟩ := exists_prefix ou (xu (mem_singleton x)) 0
  refine ⟨n,fin.toFinset,by simpa using sub,fun y hy w hw => ?_⟩
  obtain ⟨k,hk,hb⟩ := mem_iUnion₂.mp (uv (show (y,w) ∈ U ×ˢ V from ⟨hn hy,wv hw⟩))
  exact ⟨k, fin.mem_toFinset.mpr hk, hb⟩

end Estimates
end
end FirstJump.Recovery
