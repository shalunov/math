import NTNAction
import NTNStripes

/-! Build the first actual word family over 4096 symbols, then concatenate
those words in the second substitution. The old projection is derived by
comparing the first birth's literal central substrings. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Sizes
open Symbolic Window History

variable (S : Sizes) (u : Pos)
def initial : Sizes where
  D := 4
  U := u.val
  V := 32
  K := S.V
  B := S.old^2
  stripes := le_rfl
  even := by decide
  repeats := u.property
  many := by decide
  seeds := S.Vpos
  labels := pow_pos (Nat.mul_pos (by decide) S.Vpos) 2

theorem initial_size : (2*(S.initial u).K)^2 = (S.initial u).B := rfl

def alphabet : (S.initial u).Letter ≃ Fin (2^12) :=
  (prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def expand (a : S.Letter) : (S.initial u).Row := (a.1,a.1,finProdFinEquiv.symm a.2)

theorem expand_inj : Injective (S.expand u) := by
  intro a b h
  exact Prod.ext (Prod.mk.inj h).1
    (finProdFinEquiv.symm.injective (Prod.mk.inj (Prod.mk.inj h).2).2)

variable (p₀ : ℕ)
abbrev baseLength := (S.initial u).J * width p₀ (S.initial u).L
def original (a : S.Letter) (i : Fin (S.baseLength u p₀)) :=
  S.alphabet u ((S.initial u).common (S.initial_size u) p₀ true (S.expand u a) i)

theorem original_flat (a : S.Letter) : Flat (S.original u p₀ a) :=
  ((S.initial u).common_flat (S.initial_size u) p₀ true (S.expand u a)).rename (S.alphabet u)

variable {p₀}
theorem original_inj (hp₀ : 2 ≤ p₀) : Injective (S.original u p₀) := by
  intro a b he
  exact S.expand_inj u ((S.initial u).row_injective (S.initial_size u) hp₀ true
    (funext fun i => (S.alphabet u).injective (congrFun he i)))

def related (p₀ : ℕ) (a b : S.Letter) :=
  ∀ i, central p₀ (S.initial u).J (S.baseLength u p₀) i.val →
    S.original u p₀ a i = S.original u p₀ b i

theorem original_iff (hp₀ : 2 ≤ p₀) (a b : S.Letter) :
    S.related u p₀ a b ↔ a.1 = b.1 := by
  have he := (S.initial u).birth_iff (S.initial_size u) hp₀ (S.expand u a) (S.expand u b)
  unfold related original
  simp only [Equiv.apply_eq_iff_eq]
  rw [he]
  exact ⟨fun h => (Prod.mk.inj h).1, fun h => Prod.ext h h⟩

theorem original_surj : Surjective (fun a : S.Letter => a.1) := by
  intro a
  exact ⟨(a,⟨0,Nat.mul_pos (by decide) S.Vpos⟩),rfl⟩

theorem old_count : Fintype.card S.OldClass = S.old := by simp [OldClass,old]

theorem old_fiber (hp₀ : 2 ≤ p₀) (a : S.Letter) :
    {b | S.related u p₀ b a}.ncard = S.old := by
  let f := fun x : Fin S.old => (a.1,x)
  have he : {b | S.related u p₀ b a} = Set.range f := by
    ext b
    simp only [Set.mem_ofPred_eq, S.original_iff u hp₀]
    exact ⟨fun h => ⟨b.2,Prod.ext h.symm rfl⟩,fun ⟨_,h⟩ => (congrArg Prod.fst h).symm⟩
  rw [he,Set.ncard_range_of_injective (show Injective f from fun _ _ h => (Prod.mk.inj h).2),
    Nat.card_eq_fintype_card,Fintype.card_fin]

variable (h : (2*S.K)^2 = S.B) (p₀ p : ℕ) (child : Bool)
abbrev nextLength := S.J * width p S.L

def odometer (z : S.Row) (i : Fin (S.nextLength p*S.baseLength u p₀)) :=
  S.original u p₀ (S.common h p child z i.divNat) i.modNat

theorem odometer_at (z : S.Row) (i : S.pos p) (j : Fin (S.baseLength u p₀)) :
    S.odometer u h p₀ p child z (finProdFinEquiv (i,j)) =
      S.original u p₀ (S.common h p child z i) j :=
  apply_pair (fun i j => S.original u p₀ (S.common h p child z i) j) i j

variable {p₀ p}
theorem odometer_inj (hp₀ : 2 ≤ p₀) (hp : 2 ≤ p) :
    Injective (S.odometer u h p₀ p child) := by
  intro a b he
  apply S.row_injective h hp child
  funext i
  apply S.original_inj u hp₀
  funext j
  exact (S.odometer_at u h p₀ p child a i j).symm.trans
    ((congrFun he _).trans (S.odometer_at u h p₀ p child b i j))

theorem odometer_product (hp₀ : 2 ≤ p₀) (hp : 2 ≤ p) (a b : S.Row) :
    (∀ i : S.pos p, ∀ j : Fin (S.baseLength u p₀),
       central p₀ (S.initial u).J (S.baseLength u p₀) j.val →
       S.odometer u h p₀ p child a (finProdFinEquiv (i,j)) =
         S.odometer u h p₀ p child b (finProdFinEquiv (i,j))) ↔ a.1 = b.1 := by
  simp_rw [odometer_at]
  refine Iff.trans ?_ (S.product_iff h hp child a b)
  exact forall_congr' (fun _ => S.original_iff u hp₀ _ _)

theorem odometer_birth (hp₀ : 2 ≤ p₀) (hp : 2 ≤ p) (a b : S.Row) :
    (∀ i : S.pos p, central p S.J (S.nextLength p) i.val →
     ∀ j : Fin (S.baseLength u p₀), S.odometer u h p₀ p true a (finProdFinEquiv (i,j)) =
       S.odometer u h p₀ p true b (finProdFinEquiv (i,j))) ↔ S.q a = S.q b := by
  simp_rw [odometer_at]
  refine Iff.trans ?_ (S.birth_iff h hp a b)
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    ⟨fun he => S.original_inj u hp₀ (funext he),fun he => by rw [he];simp⟩

end ToralAbC.Nested.Sizes
