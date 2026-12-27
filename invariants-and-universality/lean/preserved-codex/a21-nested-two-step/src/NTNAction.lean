import NTNHistory
import NTNRows

/-! The actual first nontrivial inherited subgroup. At the next positive
observation a sibling gives a second involution at depth one, and a child
gives a new depth-two generator mapped to its parent. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested
open Symbolic Branch History

def toggle {n : ℕ} (x : ZMod 2) : Perm (Fin n) :=
  Feldman.order (decide (x = 1))

theorem toggle_zero {n : ℕ} (i : Fin n) : toggle 0 i = i := by
  simp [toggle,Feldman.order]
theorem toggle_one {n : ℕ} (i : Fin n) : toggle 1 i = i.rev := by
  simp [toggle,Feldman.order]
theorem binary (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

theorem toggle_add {n : ℕ} (x y : ZMod 2) (i : Fin n) :
    toggle (x+y) i = toggle x (toggle y i) := by
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;>
    simp [show (1:ZMod 2)+1=0 by decide,toggle_one,toggle_zero]

theorem toggle_free {n : ℕ} (hn : Even n) (x : ZMod 2) (i : Fin n) (h : toggle x i = i) :
    x = 0 := by
  rcases binary x with rfl|rfl
  · rfl
  · rw [toggle_one] at h
    have hh := congrArg Fin.val h
    rw [Fin.val_rev] at hh
    obtain ⟨k,hk⟩ := hn
    omega

namespace History
variable (T : Trees)

abbrev early (g : Branch.Vector) :=
  Visible (cut (bits T) (active T 1+1)) 0 g
abbrev later (r : ℕ) (g : Branch.Vector) :=
  Visible (cut (bits T) (active T 2+1)) r g

theorem single_of {g : Branch.Vector} {v : List ℕ} (h : ∀ u ∈ g.support, u = v) :
    g = Finsupp.single v (g v) := by
  ext u
  by_cases e : v = u
  · subst u;simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    exact Finsupp.notMem_support_iff.mp (fun hu => e (h u hu).symm)

theorem early_form {g : Branch.Vector} (hg : early T g) :
    g = Finsupp.single (first T) (g (first T)) := by
  apply single_of
  intro u hu
  have h := hg hu
  rwa [visible_first,Finset.mem_singleton] at h

theorem early_parity {g : Branch.Vector} (hg : early T g) :
    parity g = g (first T) := by
  conv => lhs; rw [early_form T hg]
  exact Finsupp.sum_single_index rfl

theorem early_later {g : Branch.Vector} (hg : early T g) : later T 0 g :=
  visible_mono T (Nat.succ_le_succ ((active_increasing T).monotone (by decide))) hg

theorem early_zero {g : Branch.Vector} (hg : early T g) : g (second T) = 0 := by
  conv => lhs; rw [early_form T hg]
  exact Finsupp.single_eq_of_ne (distinct T).symm

theorem early_generator : early T (Finsupp.single (first T) 1) := by
  unfold early Visible
  rw [visible_first,Finsupp.support_single _ one_ne_zero]

theorem child_form {g : Branch.Vector} (hg : later T 1 g) :
    g = Finsupp.single (second T) (g (second T)) := by
  apply single_of
  intro u hu
  obtain ⟨hl,he⟩ := (visible_second T 1 u).mp (hg hu)
  rcases he with rfl | he
  · rw [first_length] at hl;contradiction
  · exact he

theorem actual_parent (hc : (second T).length = 2) {g : Branch.Vector} (hg : later T 1 g) :
    rho 0 g = Finsupp.single (first T) (g (second T)) := by
  have h : (second T).take 1 = first T := ((cases_two T).resolve_left (by omega)).2
  conv => lhs; rw [child_form T hg]
  rw [rho,Finsupp.mapDomain_single,h]

theorem child_generator (hc : (second T).length = 2) :
    later T 1 (Finsupp.single (second T) 1) := by
  intro u hu
  rw [Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hu
  subst u
  exact (visible_second T _ _).mpr ⟨hc,Or.inr rfl⟩

theorem sibling_generator (hc : (second T).length = 1) :
    later T 0 (Finsupp.single (second T) 1) := by
  intro u hu
  rw [Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hu
  subst u
  exact (visible_second T _ _).mpr ⟨hc,Or.inr rfl⟩
end History

namespace Sizes
variable (S : Sizes) (T : Trees)

def move (g : Branch.Vector) : Perm S.Key :=
  prodCongr (toggle (g (first T))) (toggle (g (second T)))
def upper (g : Branch.Vector) : Perm S.Second :=
  prodCongr (S.move T (rho 0 g)) (Equiv.refl _)

theorem move_zero (a : S.Key) : S.move T 0 a = a := by simp [move,toggle_zero,Prod.map]
theorem move_add (g h : Branch.Vector) (a : S.Key) :
    S.move T (g+h) a = S.move T g (S.move T h a) := by
  exact Prod.ext (toggle_add (g (first T)) (h (first T)) a.1)
    (toggle_add (g (second T)) (h (second T)) a.2)

theorem move_free (hk : Even S.K) {g : Branch.Vector} (hg : later T 0 g) (a : S.Key)
    (he : S.move T g a = a) : g = 0 := by
  have h₁ := toggle_free (by decide : Even 2) (g (first T)) a.1 (congrArg Prod.fst he)
  have h₂ := toggle_free hk (g (second T)) a.2 (congrArg Prod.snd he)
  ext u
  by_cases hu : u ∈ g.support
  · rcases ((visible_second T _ _).mp (hg hu)).2 with rfl|rfl
    · exact h₁
    · exact h₂
  · exact Finsupp.notMem_support_iff.mp hu

theorem upper_zero (a : S.Second) : S.upper T 0 a = a := by
  have hh : rho 0 0 = 0 := by simp [rho]
  exact Prod.ext (by change S.move T (rho 0 0) a.1 = a.1;rw [hh,move_zero]) rfl

theorem upper_add (g h : Branch.Vector) (a : S.Second) :
    S.upper T (g+h) a = S.upper T g (S.upper T h a) := by
  unfold upper; rw [rho_add]
  exact Prod.ext (S.move_add T _ _ a.1) rfl

theorem subordinate (g : Branch.Vector) (a : S.Second) :
    (S.upper T g a).1 = S.move T (rho 0 g) a.1 := rfl

theorem upper_free (hk : Even S.K) (hc : (second T).length = 2)
    {g : Branch.Vector} (hg : later T 1 g) (a : S.Second)
    (he : S.upper T g a = a) : g = 0 := by
  have h := S.move_free T hk (visible_rho (by decide : 0 ≤ 1) hg) a.1 (congrArg Prod.fst he)
  rw [actual_parent T hc hg,Finsupp.single_eq_zero] at h
  rw [child_form T hg,h,Finsupp.single_zero]

def oldMove (g : Branch.Vector) : Perm S.OldClass :=
  prodCongr (toggle (g (first T))) (Equiv.refl _)

theorem inherited (h : (2*S.K)^2 = S.B) {p : ℕ} (hp : 2 ≤ p) (child : Bool)
    {g : Branch.Vector} (hg : early T g) (z w : S.Row) (hw : w.1 = S.move T g z.1)
    (i : S.pos p) :
    (S.common h p child w i).1 =
      S.oldMove T g (S.common h p child z (toggle (parity g) i)).1 := by
  rw [early_parity T hg]
  have hz := early_zero T hg
  rcases binary (g (first T)) with he|he
  · have ha : w.1 = z.1 := by simpa [move,he,hz,toggle_zero,Prod.map] using hw
    rw [he,toggle_zero]
    have hh := (S.product_iff h hp child w z).mpr ha i
    simpa [oldMove,he,toggle_zero,Prod.map] using hh
  · have ha : w.1 = S.flipKey z.1 := by simpa [move,he,hz,toggle_one,toggle_zero,
      Prod.map,flipKey] using hw
    rw [he,toggle_one]
    simpa [oldMove,he,toggle_one,Prod.map,flip] using S.inherited_skew h p child z w ha i
end Sizes
end ToralAbC.Nested
