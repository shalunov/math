import IU1636RealHost

/-! One local bijection between the labels and all the reals. Reserve
infinitely many distinct reals at every index. At the first occurrence
of each remaining real, shift the reserved sequence by one. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal IU1631 IU1632 IU1633 RealCount
variable {A : Type} [CompleteBooleanAlgebra A]

def Bijection (r : Labels → RealName A) : Prop :=
  (∀ i j, i ≠ j → ∀ p, Agree p (r i) (r j) → p = ⊥) ∧
    ∀ x, (⨆ i, coincide x (r i)) = ⊤

theorem agree_trans {p : A} {x y z : RealName A} (h : Agree p x y) (k : Agree p y z) :
    Agree p x z := fun n => (h n).trans (k n)

def branch (p : A) (x y : RealName A) : RealName A := fun n => (p ⊓ x n) ⊔ (pᶜ ⊓ y n)

theorem branch_left (p : A) (x y : RealName A) : Agree p (branch p x y) x := by
  intro n
  simp only [branch, inf_sup_left,inf_left_idem,← inf_assoc,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq]

theorem branch_right (p : A) (x y : RealName A) : Agree pᶜ (branch p x y) y := by
  intro n
  simp only [branch, inf_sup_left,inf_left_idem,← inf_assoc,compl_inf_eq_bot,bot_inf_eq,bot_sup_eq]

theorem classify {p q : A} {x y z : RealName A} (hp : p ≠ ⊥) (h : Agree p x (branch q y z)) :
    ∃ b ≤ p, b ≠ ⊥ ∧ (b ≤ q ∧ Agree b x y ∨ b ≤ qᶜ ∧ Agree b x z) := by
  by_cases hq : p ⊓ q = ⊥
  · have hl := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hq)
    exact ⟨p,le_rfl,hp,Or.inr ⟨hl,agree_trans h (restrictAgree (branch_right q y z) hl)⟩⟩
  exact ⟨p ⊓ q,inf_le_left,hq,Or.inl ⟨inf_le_right,
    agree_trans (restrictAgree h inf_le_left) (restrictAgree (branch_left q y z) inf_le_right)⟩⟩

theorem bijection (h : RealList A) (hl : Lower A lam) :
    ∃ r : Labels → RealName A, Bijection r := by
  obtain ⟨f,c,hs,hc⟩ := canonical h
  obtain ⟨r,hr⟩ := hl
  have sz : #(Labels × ℕ) = #Labels := by
    rw [mk_prod,lift_id,lift_id,mk_nat,label_card,mul_eq_max uncountable_lam.le le_rfl,
      max_eq_left uncountable_lam.le]
  obtain ⟨u⟩ := Cardinal.eq.mp sz
  let M (x : RealName A) := ⨆ j, coincide x (r j)
  let N (i : Labels) := (c (f i)).piece i ⊓ (M (f i))ᶜ
  let s (i : Labels) (n : ℕ) := r (u (i,n))
  let t (i : Labels) : ℕ → RealName A := fun n => Nat.casesOn (motive := fun _ => RealName A) n (f i) (s i)
  let g (i : Labels) (n : ℕ) := branch (N i) (t i n) (s i n)
  have mark (i j : Labels) (m n : ℕ) (p : A) (hp : p ≠ ⊥) (he : Agree p (s i m) (s j n)) :
      i = j ∧ m = n :=
    Prod.mk.inj (u.injective (by_contra fun hn => hp (hr _ _ hn _ he)))
  have diff (i j : Labels) (n : ℕ) (p : A) (hp : p ≠ ⊥) (hi : p ≤ N i)
      (he : Agree p (f i) (s j n)) : False :=
    hp (bot_unique ((le_inf ((below.mpr he).trans (le_iSup (fun k => coincide (f i) (r k))
      (u (j,n)))) (hi.trans inf_le_right)).trans inf_compl_eq_bot.le))
  have inv (i j : Labels) (m n : ℕ) (p : A) (hp : p ≠ ⊥)
      (he : Agree p (g i m) (g j n)) : i = j ∧ m = n := by
    obtain ⟨q,_,hq,hj⟩ := classify hp he
    rcases hj with ⟨hj,he⟩|⟨hj,he⟩
    · obtain ⟨b,hb,hb',hi⟩ := classify hq (show Agree q (t j n) (g i m) from fun k => (he k).symm)
      rcases hi with ⟨hi,h⟩|⟨hi,h⟩
      · cases m <;> cases n
        · have hc' := (le_inf le_rfl ((hb.trans hj).trans (show N j ≤ (c (f j)).piece j from inf_le_left))).trans
            (hc b (f j) (f i) h j)
          have heq : i = j := by
            by_contra hn
            exact hb' (bot_unique ((le_inf (hi.trans inf_le_left) hc').trans ((c (f i)).apart hn).le_bot))
          exact ⟨heq,rfl⟩
        · exact (diff i j _ b hb' hi (fun k => (h k).symm)).elim
        · exact (diff j i _ b hb' (hb.trans hj) h).elim
        · obtain ⟨h₁,h₂⟩ := mark _ _ _ _ b hb' h
          exact ⟨h₁.symm,congrArg Nat.succ h₂.symm⟩
      · cases n with
        | zero => exact (diff j i _ b hb' (hb.trans hj) h).elim
        | succ k =>
          obtain ⟨rfl,_⟩ := mark j i k m b hb' h
          exact (hb' (bot_unique ((le_inf (hb.trans hj) hi).trans inf_compl_eq_bot.le))).elim
    · obtain ⟨b,hb,hb',hi⟩ := classify hq (show Agree q (s j n) (g i m) from fun k => (he k).symm)
      rcases hi with ⟨hi,h⟩|⟨hi,h⟩
      · cases m with
        | zero => exact (diff i j _ b hb' hi (fun k => (h k).symm)).elim
        | succ k =>
          obtain ⟨rfl,_⟩ := mark j i n k b hb' h
          exact (hb' (bot_unique ((le_inf hi (hb.trans hj)).trans inf_compl_eq_bot.le))).elim
      exact mark i j m n b hb' fun k => (h k).symm
  let R (a : Labels) := g (u.symm a).1 (u.symm a).2
  have hg (i n) : R (u (i,n)) = g i n := by simp [R]
  refine ⟨R,fun a b hne p he => ?_,fun x => ?_⟩
  · by_contra hp
    exact hne (u.symm.injective (Prod.ext (inv _ _ _ _ p hp he).1 (inv _ _ _ _ p hp he).2))
  let total := ⨆ i, coincide x (R i)
  have mo : M x ≤ total := by
    refine iSup_le fun a => ?_
    obtain ⟨⟨i,n⟩,rfl⟩ := u.surjective a
    rw [← sup_inf_inf_compl (x := coincide x (s i n)) (y := N i)]
    refine sup_le (le_iSup_of_le (u (i,n+1)) ?_) (le_iSup_of_le (u (i,n)) ?_)
    · rw [hg]
      exact below.mpr (agree_trans (below.mp inf_le_left) (fun k =>
        ((restrictAgree (branch_left (N i) (t i (n+1)) (s i (n+1))) inf_le_right) k).symm))
    · rw [hg]
      exact below.mpr (agree_trans (below.mp inf_le_left) (fun k =>
        ((restrictAgree (branch_right (N i) (t i n) (s i n)) inf_le_right) k).symm))
  refine top_unique (le_trans (sup_compl_eq_top (x := M x)).ge (sup_le mo ?_))
  refine pieces_cases (c x) fun i => le_iSup_of_le (u (i,0)) ?_
  rw [hg]
  have hi : (M x)ᶜ ⊓ (c x).piece i ≤ N i := by
    refine le_inf (hc _ _ _ (restrictAgree (hs x i) (show (M x)ᶜ ⊓ (c x).piece i ≤ (c x).piece i from inf_le_right)) i
      |>.trans' (le_inf le_rfl inf_le_right)) ?_
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iSup_iff.mpr
    intro j
    refine disjoint_iff_inf_le.mpr ((le_inf (inf_le_left.trans inf_le_left) ?_).trans compl_inf_eq_bot.le)
    exact ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
      (changeLeft (x := f i) (y := x) (fun k => (hs x i k).symm) (r j))).trans (le_iSup (fun k => coincide x (r k)) j)
  exact below.mpr (agree_trans (restrictAgree (hs x i) inf_le_right)
    (fun k => ((restrictAgree (branch_left (N i) (t i 0) (s i 0)) hi) k).symm))
end IU.Model1636.Steps
