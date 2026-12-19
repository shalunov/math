module
public import StepCount
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.Count
namespace Grid

variable {α β : Type}

theorem split {S : Finset α} {P Q : α → Prop} {M N : ℕ}
    (h : ∀ z ∈ S, P z ∨ Q z)
    (hp : ∀ U ⊆ S, (∀ z ∈ U, P z) → U.card ≤ M)
    (hq : ∀ U ⊆ S, (∀ z ∈ U, Q z) → U.card ≤ N) : S.card ≤ M+N := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) P]
  exact Nat.add_le_add (hp _ (Finset.filter_subset ..) fun z hz => (Finset.mem_filter.mp hz).2)
    (hq _ (Finset.filter_subset ..) fun z hz =>
      (h z (Finset.mem_filter.mp hz).1).resolve_left (Finset.mem_filter.mp hz).2)

theorem fibers {S : Finset α} {T : Finset β} {N : ℕ} {f : α → β}
    (h : ∀ z ∈ S, f z ∈ T)
    (hb : ∀ b, ∀ U ⊆ S, (∀ z ∈ U, f z = b) → U.card ≤ N) : S.card ≤ N*T.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to h N fun b _ =>
    hb b _ (Finset.filter_subset ..) fun z hz => (Finset.mem_filter.mp hz).2

theorem inject_count {S : Finset α} {T : Finset β} (f : α → β) (h : ∀ z ∈ S, f z ∈ T)
    (hi : ∀ z ∈ S, ∀ w ∈ S, f z = f w → z = w) : S.card ≤ T.card :=
  Finset.card_le_card_of_injOn f h (fun z hz w hw => hi z hz w hw)

def Rep (d : ℕ) (g : ℤ → ℝ) := ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ i : ℤ, p.eval (i : ℝ) = g i

def Axis (d e : ℕ) (f : ℤ → ℤ → ℝ) :=
  (∀ j, Rep d (fun i => f i j)) ∧ (∀ i, Rep e (f i))

def seg (L i : ℤ) := Icc (i*L) ((i+1)*L)

def mixed (L i : ℤ) (g : ℤ → ℝ) :=
  (∃ x ∈ seg L i, g x ≤ 0) ∧ (∃ x ∈ seg L i, 0 ≤ g x)

theorem root_in {p : ℝ[X]} {L i : ℤ} (h : mixed L i (fun x => p.eval ↑x)) :
    ∃ r : ℝ, p.IsRoot r ∧ (i:ℝ)*L ≤ r ∧ r ≤ ((i:ℝ)+1)*L := by
  obtain ⟨⟨x,⟨hx,hx'⟩,h₁⟩,⟨y,⟨hy,hy'⟩,h₂⟩⟩ := h
  rcases le_total (x:ℝ) (y:ℝ) with hxy|hyx
  · obtain ⟨r,⟨hr,hr'⟩,h⟩ := intermediate_value_Icc hxy p.continuous.continuousOn (show (0:ℝ) ∈ _ from ⟨h₁,h₂⟩)
    exact ⟨r,h,le_trans (by exact_mod_cast hx) hr,le_trans hr' (by exact_mod_cast hy')⟩
  · obtain ⟨r,⟨hr,hr'⟩,h⟩ := intermediate_value_Icc' hyx p.continuous.continuousOn (show (0:ℝ) ∈ _ from ⟨h₁,h₂⟩)
    exact ⟨r,h,le_trans (by exact_mod_cast hy) hr,le_trans hr' (by exact_mod_cast hx')⟩

theorem three {L : ℤ} (hL : 0 < L) (r : ℝ) (S : Finset ℤ)
    (h : ∀ i ∈ S, (i:ℝ)*L ≤ r ∧ r ≤ ((i:ℝ)+1)*L) : S.card ≤ 3 := by
  rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  have hh (i k) (hi : i ∈ S) (hk : k ∈ S) : i ≤ k+1 := by
    have hu := le_of_mul_le_mul_right ((h i hi).1.trans (h k hk).2) (show 0 < (L : ℝ) by positivity)
    exact_mod_cast hu
  have sub : S ⊆ Finset.Icc (j-1) (j+1) := fun i hi =>
    Finset.mem_Icc.mpr ⟨by have := hh j i hj hi; omega,hh i j hi hj⟩
  exact (Finset.card_le_card sub).trans (by rw [Int.card_Icc]; omega)

theorem line_count {L : ℤ} (hL : 0 < L) {d : ℕ} {g : ℤ → ℝ} (h : Rep d g)
    {x : ℤ} (hx : g x ≠ 0) (S : Finset ℤ) (hs : ∀ i ∈ S, mixed L i g) :
    S.card ≤ 3*d := by
  classical
  obtain ⟨p,hp,he⟩ := h
  have hn : p ≠ 0 := fun hz => hx (by rw [← he,hz,eval_zero])
  choose r hr hb using fun i : ↥S => root_in (p := p) (L := L) (i := i.val)
    (by simpa only [he] using hs i.val i.property)
  have hm : ∀ i ∈ (Finset.univ : Finset ↥S), r i ∈ p.roots.toFinset :=
    fun i _ => Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hr i))
  have h' := fibers (N := 3) hm (by
    intro b U _ hu
    rw [← Finset.card_image_of_injective U (Subtype.val_injective (p := fun i => i ∈ S))]
    apply three hL b
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    rw [← hu z hz]
    exact hb z)
  rw [Finset.card_univ,Fintype.card_coe] at h'
  exact h'.trans (Nat.mul_le_mul_left _ (p.roots.toFinset_card_le.trans (p.card_roots'.trans hp)))

end Grid
end EAC.ResultI.Count
end
