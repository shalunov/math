module
public import Partition13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo
variable {B K L : ℕ} {X Y : Set (Space n)}

def Sheet (r B n : ℕ) :=
  {D : Fin n → ℕ → ℝ → ℝ // ∀ j, Profile r B (D j)}

def constant (r B : ℕ) (x : Space n) (hx : inBox x) : Sheet r B n :=
  ⟨fun j k _ => if k = 0 then x j else 0,by
    intro j
    constructor
    · intro t _; exact hx j
    · simp
    · intro k _ t _
      simpa using hasDerivAt_const t (if k = 0 then x j else (0:ℝ))
    intro k hk _
    left
    intro a _ d _ _
    exact le_rfl⟩

def Pack (r B K : ℕ) (X : Set (Space n)) :=
  ∃ D : Fin K → Sheet r B n,
    ∀ x ∈ X, ∃ i t, t ∈ Ioo (0:ℝ) 1 ∧ ∀ j, (D i).val j 0 t = x j

theorem pad [Fintype I] (h : Fintype.card I ≤ K) (D : I → Sheet r B n)
    (hc : ∀ x ∈ X, ∃ i t, t ∈ Ioo (0:ℝ) 1 ∧ ∀ j, (D i).val j 0 t = x j) :
    Pack r B K X := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin K) (by simpa using h)
  let z : Sheet r B n := constant _ _ 0 (by intro i; simp)
  refine ⟨Function.extend e D (fun _ => z),fun x hx => ?_⟩
  obtain ⟨i,t,ht,he⟩ := hc x hx
  exact ⟨e i,t,ht,by rwa [e.injective.extend_apply]⟩

theorem Pack.sub (h : Pack r B K X) (hl : K ≤ L) (hy : Y ⊆ X) : Pack r B L Y := by
  obtain ⟨D,hD⟩ := h
  exact pad (by simpa using hl) D fun _ hx => hD _ (hy hx)

theorem Pack.merge [Fintype I] (S : I → Set (Space n)) (m : I → ℕ)
    (bound : ∑ i, m i ≤ K) (h : ∀ i, Pack r B (m i) (S i))
    (hc : ∀ x ∈ X, ∃ i, x ∈ S i) : Pack r B K X := by
  unfold Pack at h
  choose D hD using h
  refine pad (I := Σ i, Fin (m i)) (by simpa [Fintype.card_sigma] using bound)
    (fun a => D a.1 a.2) ?_
  intro x hx
  obtain ⟨i,hi⟩ := hc _ hx
  obtain ⟨j,t,ht,he⟩ := hD i x hi
  exact ⟨⟨i,j⟩,t,ht,he⟩

theorem vacant : Pack r B K (∅ : Set (Space n)) :=
  ⟨fun _ => constant _ _ 0 (by intro i; simp),by simp⟩

theorem one (x : Space n) (hx : inBox x) : Pack r B 1 {x} := by
  refine ⟨fun _ => constant _ _ _ hx,?_⟩
  rintro y (rfl : y = x)
  exact ⟨0,1/2,by norm_num,fun _ => rfl⟩

def Span (f : ℝ → Space n) (P : ℝ → Prop) := {x | ∃ t, t ∈ Icc (0:ℝ) 1 ∧ P t ∧ f t = x}

def cost (K L : ℕ) := (K+2) + (K+2)*(K+2)*L

theorem assemble {P : ℝ → Prop} {f : ℝ → Space n} {Q : ℝ → Prop}
    (box : ∀ t, P t → inBox (f t)) {s : Finset ℝ} (hs : s.card ≤ K)
    (h : ∀ t ∉ s, Q t ∧ (t ∈ interior {z | P z} ∨ t ∈ interior {z | ¬P z}))
    (patch : ∀ a d : ℝ, 0 ≤ a → a < d → d ≤ 1 →
      (∀ t ∈ Ioo a d, Q t) → (∀ t ∈ Ioo a d, P t) →
      Pack r B L (f '' Ioo a d)) :
    Pack r B (cost K L) (Span f P) := by
  classical
  let z := insert (0:ℝ) (insert 1 s)
  have hz : z.card ≤ K + 2 := by
    unfold z
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hs)))
  let Good := fun a d : ℝ => 0 ≤ a ∧ a < d ∧ d ≤ 1 ∧
    (∀ t ∈ Ioo a d, Q t) ∧ (∀ t ∈ Ioo a d, P t)
  let S : (↥z ⊕ (↥z × ↥z)) → Set (Space n) :=
    Sum.elim (fun a => if P a.val then {f a.val} else ∅)
      (fun p => if Good p.1.val p.2.val then f '' Ioo p.1.val p.2.val else ∅)
  refine Pack.merge S (Sum.elim (fun _ => 1) (fun _ => L)) ?_ ?_ ?_
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_coe,smul_eq_mul,mul_one]
    exact Nat.add_le_add hz (Nat.mul_le_mul_right L (Nat.mul_le_mul hz hz))
  · rintro (a|⟨a,d⟩)
    · simp only [S,Sum.elim_inl]
      split
      · exact one _ (box _ ‹_›)
      exact vacant
    simp only [S,Sum.elim_inr]
    split
    · rename_i e
      exact patch _ _ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
    exact vacant
  rintro _ ⟨t,ht,hp,rfl⟩
  by_cases he : t ∈ z
  · exact ⟨.inl ⟨t,he⟩,by simp [S,hp]⟩
  have h0 : (0:ℝ) ∈ z := by simp [z]
  have h1 : (1:ℝ) ∈ z := by simp [z]
  have lt0 := ht.1.lt_of_ne (fun e => he (e ▸ h0))
  have lt1 := ht.2.lt_of_ne (fun e => he (e.symm ▸ h1))
  obtain ⟨a,⟨ha,hat⟩,hmax⟩ := ((z.finite_toSet.inter_of_left (Iio t)).isCompact).exists_isGreatest
    ⟨0,h0,lt0⟩
  obtain ⟨d,⟨hd,hdt⟩,hmin⟩ := ((z.finite_toSet.inter_of_left (Ioi t)).isCompact).exists_isLeast
    ⟨1,h1,lt1⟩
  have ht' : t ∈ Ioo a d := ⟨hat,hdt⟩
  have H (v) (hv : v ∈ Ioo a d) := h v (by
    intro hvs
    have hvz : v ∈ z := by simp [z,hvs]
    rcases lt_trichotomy v t with hl|rfl|hr
    · exact hv.1.not_ge (hmax ⟨hvz,hl⟩)
    · exact he hvz
    exact hv.2.not_ge (hmin ⟨hvz,hr⟩))
  have hgood : Good a d := ⟨hmax ⟨h0,lt0⟩,ht'.1.trans ht'.2,hmin ⟨h1,lt1⟩,fun v hv => (H v hv).1,
    (fixed (I := Empty) (P := fun _ => P) (x := 0) (fun v hv => (H v hv).2)).resolve_right
      fun hn => hn t ht' hp⟩
  refine ⟨.inr (⟨a,ha⟩,⟨d,hd⟩),?_⟩
  simpa only [S,Sum.elim_inr,ite_eq_left hgood] using (mem_image_of_mem f ht')

end EAC.ResultI.Count.HP.Uniform
end
