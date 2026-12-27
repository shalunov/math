import IUOverlap

/-! The two edge strings and the central string in each interval of (8.16).
The layout is in natural time order, including the two pieces of the center. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested
open Symbolic

theorem flat_sum {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] [DecidableEq Y]
    {f : A ⊕ B → Y} (h₀ : Flat fun i => f (.inl i)) (h₁ : Flat fun i => f (.inr i)) : Flat f := by
  intro y
  let e : {x // f x = y} ≃ {i // f (.inl i) = y} ⊕ {i // f (.inr i) = y} := {
    toFun := fun ⟨z,h⟩ => match z with
      | .inl a => .inl ⟨a,h⟩
      | .inr b => .inr ⟨b,h⟩
    invFun := Sum.elim (fun i => ⟨.inl i.val,i.property⟩) (fun i => ⟨.inr i.val,i.property⟩)
    left_inv := by rintro ⟨a|b,h⟩ <;> rfl
    right_inv := by rintro (a|b) <;> rfl }
  rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_sum,add_mul,h₀ y,h₁ y]

namespace Window
variable {J p L : ℕ}

abbrev edge (p L : ℕ) := L*p
abbrev inner (p L : ℕ) := L*(p^2-p)
abbrev width (p L : ℕ) := edge p L + (2*inner p L + edge p L)
abbrev Pieces (p L : ℕ) :=
  Fin (edge p L) ⊕ ((Fin 2 × Fin (inner p L)) ⊕ Fin (edge p L))

theorem width_eq (p L : ℕ) : width p L = 2*p^2*L := by
  have hp : p^2-p+p = p^2 := Nat.sub_add_cancel (by nlinarith)
  unfold width inner edge
  linarith [congrArg (L * ·) hp]

theorem width_pos (hp : 0 < p) (hL : 0 < L) : 0 < width p L := by
  rw [width_eq];positivity

def pack (p L : ℕ) : Pieces p L ≃ Fin (width p L) :=
  (sumCongr (Equiv.refl _) ((sumCongr finProdFinEquiv (Equiv.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv

def place (j : Fin J) (i : Pieces p L) : Fin (J*width p L) :=
  finProdFinEquiv (j,pack p L i)

def unpack (J p L : ℕ) : Fin (J*width p L) ≃ Fin J × Pieces p L :=
  finProdFinEquiv.symm.trans (prodCongr (Equiv.refl _) (pack p L).symm)

theorem unpack_place (j : Fin J) (i : Pieces p L) :
    unpack J p L (place j i) = (j,i) := by simp [unpack,place]

theorem exhaust (i : Fin (J*width p L)) : ∃ j x, i = place (p := p) (L := L) j x := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨j,(pack p L).symm k,by simp [place]⟩

def central (p J k i : ℕ) :=
  let b := k/(2*p*J)
  b ≤ i % (k/J) ∧ i % (k/J) < k/J - b

def within (i : Pieces p L) : Prop :=
  match i with
  | .inr (.inl _) => True
  | _ => False

theorem central_place (hp : 0 < p) (hL : 0 < L) (j : Fin J) (x : Pieces p L) :
    central p J (J*width p L) (place j x).val ↔ within x := by
  have hJ := Nat.zero_lt_of_lt j.isLt
  have hW := width_pos hp hL
  have he : J*width p L / (2*p*J) = edge p L := by
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [width_eq];unfold edge;ring
  unfold central place
  rw [he,Nat.mul_div_cancel_left _ hJ,finProdFinEquiv_apply_val,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (pack p L x).isLt]
  rcases x with x|⟨b,x⟩|x
  · simp [pack,within]
  · have h := (finProdFinEquiv (b,x)).isLt
    simp only [pack,trans_apply,sumCongr_apply,Sum.map_inr,Sum.map_inl,finSumFinEquiv_apply_right,
      finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd,within]
    rw [width,Nat.add_sub_cancel_left,add_comm (2*inner p L)]
    exact iff_true_intro ⟨Nat.le_add_right _ _,Nat.add_lt_add_left h _⟩
  · simp [pack,within]; omega

def mirror (x : Pieces p L) : Pieces p L :=
  match x with
  | .inl i => .inr (.inr i.rev)
  | .inr (.inl (b,i)) => .inr (.inl (b.rev,i.rev))
  | .inr (.inr i) => .inl i.rev

theorem mirror_pack (x : Pieces p L) : (pack p L x).rev = pack p L (mirror x) := by
  apply Fin.ext
  rcases x with x|⟨b,x⟩|x <;>
    simp only [mirror,pack,trans_apply,sumCongr_apply,Sum.map_inr,Sum.map_inl,
      Equiv.refl_apply,finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,
      Fin.val_castAdd,← Feldman.rev_pair,Fin.val_rev,width]
  · omega
  · have := (finProdFinEquiv (b,x)).isLt
    omega
  · omega

theorem mirror_place (j : Fin J) (x : Pieces p L) :
    (place j x).rev = place j.rev (mirror x) := by
  rw [place,place,Feldman.rev_pair,mirror_pack]

theorem central_iff {Y : Type} (hp : 0 < p) (hL : 0 < L)
    (f g : Fin (J*width p L) → Y) :
    (∀ i, central p J (J*width p L) i.val → f i = g i) ↔
    ∀ j b x, f (place (L := L) (p := p) j (.inr (.inl (b,x)))) =
      g (place (L := L) (p := p) j (.inr (.inl (b,x)))) := by
  constructor
  · exact fun h j b x => h _ ((central_place hp hL j _).mpr trivial)
  · intro h i hi
    obtain ⟨j,x,rfl⟩ := exhaust i
    rw [central_place hp hL] at hi
    rcases x with x|⟨b,x⟩|x
    · exact hi.elim
    · exact h j b x
    · exact hi.elim

end Window
end ToralAbC.Nested
