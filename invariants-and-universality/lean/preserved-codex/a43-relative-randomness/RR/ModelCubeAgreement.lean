import RR.ModelCubeCoinPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

def CrossLe (f : Fn M) (a : N M) (g : Fn M) (b : N M) :=
  ∀ p q, stretch (lo (f (cp a p))) q ≤ stretch (hi (g (cp b q))) p

theorem via_middle {r : Fn M} (u : CrossLe f a g b) (v : CrossLe g b r c)
    (z : Brackets g) : CrossLe f a r c := by
  intro p q
  let t := S (plus p q)
  have h := stretch_mono q (u p t)
  have k := stretch_mono p (v t q)
  rw [stretch_swap _ t,← stretch_assoc _ p] at h
  rw [← stretch_assoc _ q,comm q p,stretch_swap _ t] at k
  have j := ll h (stretch_mono _ (z.narrow _ _))
  rw [up_unit] at j
  apply (total _ _).resolve_right
  intro bad
  have i := stretch_mono t (Sle.mpr bad)
  rw [up_unit] at i
  have w := drop_add (ll i (ll j (monoL _ k)))
  have s := strictR (pow (plus p q)) (pow_pos (plus p q))
  rw [p0] at s
  unfold t pow at w
  rw [stretch_s] at w
  exact nlt w s

theorem cross_order (v : ∀ a, CrossLe f a g a) (u : ∀ a, CrossLe g a f a) (i n m : N M) :
    stretch (credit f i n) m ≤ stretch (top g i m) n ∧
    stretch (baseCost g i m) n ≤ stretch (debt f i n) m := by
  have a := stretch_mono (Chart.exponent i) (v (lo i) n m)
  have b := stretch_mono (Chart.exponent i) (u (lo i) m n)
  rw [stretch_swap _ m,stretch_swap _ n] at a b
  unfold credit top debt baseCost
  rw [stretch_add,stretch_add,stretch_add,stretch_add,stretch_swap (lo (hi i)) m,
    stretch_swap (lo (hi (hi i))) n]
  split <;> rw [zero_stretch,zero_stretch]
  · exact ⟨monoL _ a,refl _⟩
  exact ⟨refl _,monoL _ b⟩

theorem agree_bit (s : Brackets f) (r : Brackets g)
    (v : ∀ a, CrossLe f a g a) (u : ∀ a, CrossLe g a f a) (i : N M)
    (d : bit (record f) i = 1) : bit (record g) i = 1 := by
  apply Classical.byContradiction
  intro b
  obtain ⟨p,l⟩ := (coordinates s).margin i d
  have w := ((coordinates r).locate i 0 1 p (next _)).resolve_left
    (fun h => b (((coordinates r).origin _ _).mp h))
  obtain ⟨n,y⟩ := (lower_at s _ _ _).mp l
  obtain ⟨m,z⟩ := (upper_at r _ _ _).mp w
  have a := stretch_lt m y
  have k := stretch_lt n z
  rw [stretch_add,stretch_swap _ p,stretch_swap (credit _ _ _) p] at a
  rw [stretch_add,stretch_swap _ p,stretch_swap (baseCost _ _ _) p,stretch_swap 1] at k
  have h := cross_order v u i n m
  exact nlt (monoL _ (stretch_mono _ h.2)) (trans (tll a (stretch_mono _ h.1)) k)

theorem agree_record (s : Brackets f) (r : Brackets g)
    (v : ∀ a, CrossLe f a g a) (u : ∀ a, CrossLe g a f a) : record f = record g := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one]
  exact ⟨agree_bit s r v u i,agree_bit r s u v i⟩

end RR.Internal.Cubical
