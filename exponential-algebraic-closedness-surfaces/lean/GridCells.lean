module
public import GridEdges
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.Grid
variable {L i j : ℤ} {d e : ℕ} {f : ℤ → ℤ → ℝ}

def Inside (L : ℤ) (z : Z2) (p : ℤ → ℤ → Prop) :=
  ∀ x ∈ seg L z.1, ∀ y ∈ seg L z.2, p x y

def Cell (L : ℤ) (f : ℤ → ℤ → ℝ) (z : Z2) :=
  ¬ (Inside L z (fun x y => 0 < f x y) ∨ Inside L z (fun x y => f x y < 0))

def Interior (L : ℤ) (f : ℤ → ℤ → ℝ) (z : Z2) :=
  ¬ (Inside L z (fun x y => 0 ≤ diff f x y) ∨ Inside L z (fun x y => diff f x y ≤ 0))

theorem sign {g : ℤ → ℝ} (h : ¬mixed L i g) :
    (∀ x ∈ seg L i, 0 < g x) ∨ (∀ x ∈ seg L i, g x < 0) := by
  unfold mixed at h
  by_cases ha : ∃ x ∈ seg L i, g x ≤ 0
  · right
    exact fun x hx => lt_of_not_ge fun hh => h ⟨ha,x,hx,hh⟩
  left
  exact fun x hx => lt_of_not_ge fun hh => ha ⟨x,hx,hh⟩

theorem alternatives (hL : 0 < L) (z : Z2) (h : Cell L f z) :
    mixed L z.1 (fun i => f i ((z.2+0)*L)) ∨
    mixed L z.1 (fun i => f i ((z.2+1)*L)) ∨
    mixed L z.2 (fun j => f ((z.1+0)*L) j) ∨ Interior L f z := by
  rw [add_zero,add_zero]
  refine or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ =>
    or_iff_not_imp_left.mpr fun h₃ => ?_
  have hlo (i : ℤ) : i*L ∈ seg L i := ⟨le_rfl,by rw [add_mul,one_mul]; omega⟩
  have hhi (i : ℤ) : (i+1)*L ∈ seg L i := ⟨by rw [add_mul,one_mul]; omega,le_rfl⟩
  have endpoints :
      ((∀ x ∈ seg L z.1, 0 < f x (z.2*L)) ∧ (∀ x ∈ seg L z.1, 0 < f x ((z.2+1)*L))) ∨
      ((∀ x ∈ seg L z.1, f x (z.2*L) < 0) ∧ (∀ x ∈ seg L z.1, f x ((z.2+1)*L) < 0)) := by
    rcases sign h₃ with hp|hn
    · left
      exact ⟨(sign h₁).resolve_right (fun h => (hp _ (hlo _)).asymm (h _ (hlo _))),
        (sign h₂).resolve_right (fun h => (hp _ (hhi _)).asymm (h _ (hlo _)))⟩
    right
    exact ⟨(sign h₁).resolve_left (fun h => (hn _ (hlo _)).asymm (h _ (hlo _))),
      (sign h₂).resolve_left (fun h => (hn _ (hhi _)).asymm (h _ (hlo _)))⟩
  intro hh
  apply h
  rcases hh with hh|hh
  · have hm (x) (hx : x ∈ seg L z.1) : MonotoneOn (f x) (seg L z.2) :=
      monotoneOn_of_le_succ ordConnected_Icc (fun y _ hy _ => sub_nonneg.mp (hh x hx y hy))
    rcases endpoints with hp|hn
    · exact Or.inl (fun x hx _ hy => (hp.1 x hx).trans_le (hm x hx (hlo _) hy hy.1))
    · exact Or.inr (fun x hx _ hy => (hm x hx hy (hhi _) hy.2).trans_lt (hn.2 x hx))
  · have hm (x) (hx : x ∈ seg L z.1) : AntitoneOn (f x) (seg L z.2) :=
      antitoneOn_of_succ_le ordConnected_Icc (fun y _ hy _ => sub_nonpos.mp (hh x hx y hy))
    rcases endpoints with hp|hn
    · exact Or.inl (fun x hx _ hy => (hp.2 x hx).trans_le (hm x hx hy (hhi _) hy.2))
    · exact Or.inr (fun x hx _ hy => (hm x hx (hlo _) hy hy.1).trans_lt (hn.1 x hx))

def cost (d e : ℕ) :=
  (e+3*d)+(e+3*d)+(d+3*e)

def budget (d : ℕ) : ℕ → ℕ
  | 0 => cost d 0
  | e+1 => cost d (e+1) + budget d e

theorem cells_aux (hL : 0 < L) (ha : Axis d e f) {x y : ℤ} (hn : f x y ≠ 0)
    (J : Finset ℤ) (S : Finset Z2) (hs : ∀ z ∈ S, z.1 ∈ J ∧ z.2 ∈ J)
    (hc : ∀ z ∈ S, Cell L f z) (R : ℕ)
    (ih : ∀ T ⊆ S, (∀ z ∈ T, Interior L f z) → T.card ≤ R) :
    S.card ≤ cost d e * J.card + R := by
  unfold cost
  rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc,Nat.add_assoc]
  simp only [Nat.add_mul]
  apply split (fun z hz => alternatives hL z (hc z hz))
  · intro U hu hh
    exact edges hL ha hn Prod.fst Prod.snd (fun _ _ h => h) 0 J U (fun z hz => hs z (hu hz)) hh
  intro U hu hh
  apply split hh
  · intro T ht hh'
    exact edges hL ha hn Prod.fst Prod.snd (fun _ _ h => h) 1 J T (fun z hz => hs z (hu (ht hz))) hh'
  intro T ht hh'
  apply split hh'
  · intro D hd h
    exact edges (f := fun i j => f j i) hL ⟨ha.2,ha.1⟩ hn Prod.snd Prod.fst
      Prod.swap_injective 0 J D (fun z hz => (hs z (hu (ht (hd hz)))).symm) h
  · exact fun D hd => ih D (hd.trans (ht.trans hu))

theorem cells (hL : 0 < L) (ha : Axis d e f) {x y : ℤ} (hn : f x y ≠ 0)
    (J : Finset ℤ) (S : Finset Z2) (hs : ∀ z ∈ S, z.1 ∈ J ∧ z.2 ∈ J)
    (hc : ∀ z ∈ S, Cell L f z) : S.card ≤ budget d e * J.card := by
  induction e generalizing f S x y with
  | zero =>
    rw [budget,← Nat.add_zero (cost d 0 * J.card)]
    apply cells_aux hL ha hn J S hs hc
    intro T _ ht
    have he : T = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      ht z hz (Or.inl fun i _ j _ => (bottom ha i j).ge)
    simp [he]
  | succ e ih =>
    rw [budget,Nat.add_mul]
    apply cells_aux hL ha hn J S hs hc
    intro T hT ht
    by_cases h : ∀ i j, diff f i j = 0
    · have he : T = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
        ht z hz (Or.inl fun i _ j _ => (h i j).ge)
      simp [he]
    push Not at h
    obtain ⟨i,j,hij⟩ := h
    apply ih (descend ha) hij T (fun z hz => hs z (hT hz))
    intro z hz h
    exact ht z hz (h.imp (fun h i hi j hj => (h i hi j hj).le)
      (fun h i hi j hj => (h i hi j hj).le))

end EAC.ResultI.Count.Grid
end
