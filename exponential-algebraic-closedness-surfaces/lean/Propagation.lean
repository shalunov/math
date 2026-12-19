module
public import Refinement
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP
variable {α ι : Type} {m n p w N : ℕ}

def Size (P : α → Prop) (m : ℕ) :=
  ∀ s : Finset α, (∀ x ∈ s, P x) → s.card ≤ m

theorem Size.mono {P : α → Prop} (h : Size P m) (he : m ≤ n) : Size P n :=
  fun s hs => (h s hs).trans he

theorem Size.singleton {P : α → Prop} (h : ∀ x y, P x → P y → x = y) : Size P 1 := by
  intro s hs
  exact Finset.card_le_one.mpr fun x hx y hy => h x y (hs x hx) (hs y hy)

theorem Size.cover [Fintype ι] {P : α → Prop} (Q : ι → α → Prop)
    (hsub : ∀ x, P x → ∃ i, Q i x) (h : ∀ i, Size (Q i) m) :
    Size P (Fintype.card ι * m) := by
  classical
  intro s hs
  let T := fun i => s.filter (Q i)
  have hinc : s ⊆ Finset.univ.biUnion T := by
    intro x hx
    obtain ⟨i,hi⟩ := hsub x (hs x hx)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  apply (Finset.card_le_card hinc).trans
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (T i).card) m
    (fun i _ => h i (T i) fun _ hx => (Finset.mem_filter.mp hx).2)

theorem Size.combine {P Q S : α → Prop} (hp : Size P m) (hq : Size Q n)
    (h : ∀ x, S x → P x ∨ Q x) : Size S (m+n) := by
  intro s hs
  exact Grid.split (fun x hx => h x (hs x hx)) (fun U _ => hp U) (fun U _ => hq U)

def values (f : Space n → α) (N w : ℕ) (X : Set (Space n)) (a : α) :=
  ∃ x ∈ X, boundedInteger N w x ∧ f x = a

theorem union_values [Fintype ι] {f : Space n → α} {X : Set (Space n)}
    (Y : ι → Set (Space n))
    (h : ∀ x ∈ X, boundedInteger N w x → ∃ i, x ∈ Y i)
    (hb : ∀ i, Size (values f N w (Y i)) m) :
    Size (values f N w X) (Fintype.card ι * m) := by
  apply Size.cover (fun i => values f N w (Y i)) _ hb
  rintro _ ⟨x,hx,hz,rfl⟩
  obtain ⟨i,hi⟩ := h x hx hz
  exact ⟨i,x,hi,hz,rfl⟩

def cost : ℕ → ℕ
  | 0 => 0
  | p+1 => (p+1) + cost p

def prev (p : ℕ) := cost (p-1)

theorem cost_step (p : ℕ) : p + prev p = cost p := by
  cases p <;> rfl

def Growth (p w : ℕ) (A : Set (Set (Space n))) (S : Set (Space n)) (f : Space n → α) :=
  ∃ M C : ℕ, ∀ N : ℕ, M ≤ N → ∀ X ∈ A, X ⊆ S →
    Size (values f N w X) (C * N^cost p)

def NoVariation (S : Set (Space n)) (f : Space n → α) :=
  ∀ W ⊆ S, Regular W → ∀ x ∈ W, ∀ y ∈ W, f x = f y

theorem pieces {A B : Set (Set (Space n))} {S : Set (Space n)} {f : Space n → α}
    (h : Refinement p A B) (hc : NoVariation S f)
    (ih : ∀ C : Set (Set (Space n)), Family true C → (∀ L ∈ C, Lower p L) →
      Growth (p-1) w C S f) :
    ∃ M D : ℕ, ∀ N : ℕ, M ≤ N → ∀ X ∈ A, X ⊆ S → ∀ Y ∈ B,
      Size (values f N w (X ∩ Y)) (D*N^prev p) := by
  obtain ⟨C,k,l,hC,hl,hd⟩ := h
  obtain ⟨M,D,hi⟩ := ih C hC hl
  refine ⟨M+1,k*D+k*l,fun N hN X hX hx Y hY => ?_⟩
  obtain ⟨L,W,hW,hL,hu⟩ := hd X hX Y hY
  have h₁ := Size.cover (P := fun a => ∃ i, values f N w (L i) a)
    (fun i => values f N w (L i)) (fun _ he => he)
    (fun i => hi N (by omega) _ (hL i).1 ((hL i).2.trans hx))
  have h₂ := Size.cover (P := fun a => ∃ i, values f N w (W i) a)
    (fun i => values f N w (W i)) (fun _ he => he)
    (m := 1) (by
      intro i
      apply Size.singleton
      rintro _ _ ⟨x,hm,_,rfl⟩ ⟨y,hn,_,rfl⟩
      exact hc _ ((hW i).1.trans hx) (hW i).2 _ hm _ hn)
  apply Size.mono (h₁.combine h₂ _) _
  · rintro _ ⟨x,hm,hz,rfl⟩
    rcases hu x hm with ⟨i,h⟩|⟨i,h⟩
    · exact Or.inl ⟨i,x,h,hz,rfl⟩
    exact Or.inr ⟨i,x,h,hz,rfl⟩

  · simp only [Fintype.card_fin,Fintype.card_prod,mul_one,prev,add_mul,← mul_assoc]
    apply Nat.add_le_add_left
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)

theorem propagate {A : Set (Set (Space n))} {S : Set (Space n)} {f : Space n → α}
    (h : Refinement p A (carriers n p (side p w))) (hc : NoVariation S f)
    (hp : ImageCharts p (order p w) A (powers (b := side p w) (p := p)))
    (ih : ∀ C : Set (Set (Space n)), Family true C → (∀ L ∈ C, Lower p L) →
      Growth (p-1) w C S f) :
    Growth p w A S f := by
  obtain ⟨M,D,hh⟩ := pieces h hc ih
  obtain ⟨K,hK⟩ := cover_family hp
  refine ⟨max M (threshold p w),K*D,fun N hn X hX hx => ?_⟩
  obtain ⟨hm,ht⟩ := max_le_iff.mp hn
  obtain ⟨Y,hY,hy⟩ := hK N ht X hX
  have he := union_values (f := f) (N := N) (w := w) (X := X)
    (fun i => X ∩ Y i) (fun x hz h => by
      obtain ⟨i,hi⟩ := hy x hz h
      exact ⟨i,hz,hi⟩) (fun i => hh N hm X hX hx _ (hY i))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at he
  rw [← cost_step p,pow_add,show K*D*(N^p*N^prev p) = K*N^p*(D*N^prev p) by ring]
  exact he

end EAC.ResultI.Count.HP
end
