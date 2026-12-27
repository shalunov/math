import IUReflection

/-! Disjointness of the skew orbits of the refined rows. Even arbitrary
alphabet permutations cannot erase a different fine pattern rank. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Symbolic.Expansion
open Feldman
variable (S : Sizes) {K D : ℕ}

def cell (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H)) (i : Fin (L S D K)) :
    Fin (D*width S D K) :=
  finProdFinEquiv (d,finProdFinEquiv (x,finProdFinEquiv (y,i)))

theorem order_cell (b : Bool) (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H))
    (i : Fin (L S D K)) :
    order b (cell S d x y i) = cell S (order b d) (order b x) (order b y) (order b i) := by
  have h {u v w z : ℕ} (p : Fin u) (q : Fin v) (r : Fin w) (s : Fin z) :
      order b (finProdFinEquiv (p,finProdFinEquiv (q,finProdFinEquiv (r,s)))) =
      finProdFinEquiv (order b p,finProdFinEquiv (order b q,finProdFinEquiv (order b r,order b s))) := by
    rw [order_pair,order_pair,order_pair]
  exact h d x y i

theorem cell_iff (a : Fin K) (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H))
    (i j : Fin (L S D K)) :
    row S a (cell S d x y i) = row S a (cell S d x y j) ↔
      pattern (fineIndex S a d x y) i = pattern (fineIndex S a d x y) j := by
  change row S a (finProdFinEquiv (d,(unpackSlot S D K).symm (x,y,i))) =
    row S a (finProdFinEquiv (d,(unpackSlot S D K).symm (x,y,j))) ↔ _
  simp [row_at,segment,Refinement.full]

def translate (a : Fin K) (b : Bool) (σ : Perm (Fin (letters S)))
    (i : Fin (D*width S D K)) := σ (row S a (order b i))

theorem distinguish_cell (hs : 2 ≤ S.V) {a t : Fin K} {b c : Bool}
    {σ τ : Perm (Fin (letters S))}
    (h : translate S (D := D) a b σ = translate S t c τ)
    (d : Fin D) (x : Fin (B S D K)) (y : Fin (S.H*S.H)) :
    fineIndex S a (order b d) (order b x) (order b y) =
      fineIndex S t (order c d) (order c x) (order c y) := by
  suffices H : ∀ i j : Fin (L S D K),
      pattern (fineIndex S a (order b d) (order b x) (order b y)) (order b i) =
      pattern (fineIndex S a (order b d) (order b x) (order b y)) (order b j) →
      pattern (fineIndex S t (order c d) (order c x) (order c y)) (order c i) =
      pattern (fineIndex S t (order c d) (order c x) (order c y)) (order c j) from
    distinguish hs S.scale_pos b c H
  intro i j he
  have he' : translate S a b σ (cell S d x y i) = translate S a b σ (cell S d x y j) := by
    rw [translate,translate,order_cell,order_cell,Equiv.apply_eq_iff_eq,cell_iff]
    exact he
  rw [h,translate,translate,order_cell,order_cell,Equiv.apply_eq_iff_eq,cell_iff] at he'
  exact he'

theorem translate_flat (a : Fin K) (b : Bool) (σ : Perm (Fin (letters S))) :
    Flat (translate S (D := D) a b σ) :=
  ((flat_row S a).reindex (order b)).rename σ

theorem translate_inj (hs : 2 ≤ S.V) (hD : 4 ≤ D) {a t : Fin K} {b c : Bool}
    {σ τ : Perm (Fin (letters S))}
    (h : translate S (D := D) a b σ = translate S t c τ) :
    a = t ∧ b = c ∧ σ = τ := by
  let d : Fin D := ⟨0,by omega⟩
  let x : Fin (B S D K) := ⟨0,Bpos S D K⟩
  let y : Fin (S.H*S.H) := ⟨0,Nat.mul_pos S.ph S.ph⟩
  have he := distinguish_cell S hs h d x y
  obtain ⟨rfl,hd⟩ := rank_inj (Prod.mk.inj (finProdFinEquiv.injective he)).1
  have hc : b = c := by
    have hne : d ≠ d.rev := by
      intro hh
      have hz := congrArg Fin.val hh
      rw [Fin.val_rev] at hz
      change 0 = D - (0+1) at hz
      omega
    cases b <;> cases c
    · rfl
    · exact False.elim (hne hd)
    · exact False.elim (hne hd.symm)
    · rfl
  subst c
  refine ⟨rfl,rfl,?_⟩
  have hp : 0 < Fintype.card (Fin (D * width S D K)) := by
    rw [Fintype.card_fin]; exact Nat.mul_pos (by omega) (width_pos S D K)
  have hu := surj_of_flat hp ((flat_row S a).reindex (order b))
  ext z
  obtain ⟨i,rfl⟩ := hu z
  exact congrArg Fin.val (congrFun h i)

theorem order_parity {d e : Fin D} (he : Even D) (h : d.val%2 ≠ e.val%2) (b : Bool) :
    (order b d).val%2 ≠ (order b e).val%2 := by
  cases b
  · exact h
  · change d.rev.val%2 ≠ e.rev.val%2
    rw [Fin.val_rev,Fin.val_rev]
    obtain ⟨p,hp⟩ := he
    omega

theorem translate_joint (a : Fin K) (b : Bool) (σ : Perm (Fin (letters S)))
    (he : Even D) (d : Fin D) :
    Flat fun c : Fin (width S D K) =>
      (translate S a b σ (finProdFinEquiv (d,c)),
       translate S a b σ (finProdFinEquiv (finRotate D d,c))) := by
  simp only [translate,order_pair,row_at]
  exact ((joint_segment S a (order_parity he (Refinement.cyclic (d := d) he) b)).reindex
    (order b)).rename (prodCongr σ σ)

end ToralAbC.Symbolic.Expansion
