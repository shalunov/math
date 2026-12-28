module

public import Rounds

/-!
Coordinate boxes for a possibly noninjective system. A fixed number
of products has linear cost in the current width plus a polynomial
in preceding widths. Only this triangular estimate is used to obtain
a packing constant independent of all widths.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {d k e s a b n : ℕ} {G : Type*} [Group G] {i j : Fin d}
    {w v : Width d} {m : Scheme G d} {x : Vec d} {g : G}

def Past (w : Width d) (i : Fin d) (a : ℕ) := ∀ j < i, w j ≤ a
def Through (w : Width d) (i : Fin d) (a : ℕ) := ∀ j ≤ i, w j ≤ a

theorem Past.prev (h : Past w i a) (l : j < i) : Past w j a :=
  fun k e => h k (e.trans l)
theorem Past.down (h : Past w i a) (l : j < i) : Through w j a :=
  fun k e => h k (lt_of_le_of_lt e l)
theorem Through.past (h : Through w i a) : Past w i a := fun j l => h j l.le

def Fits (w : Width d) (x : Vec d) := ∀ i, (x i).natAbs ≤ w i

def rect (m : Scheme G d) (w : Width d) := closeTest (m.eval '' {x | Fits w x})

theorem fitMem (m : Scheme G d) (p : Fits w x) : m.eval x ∈ rect m w :=
  subset_close (mem_image_of_mem _ p)

theorem rectTest (m : Scheme G d) (w : Width d) : Test (rect m w) := by
  obtain ⟨a,t⟩ := (finite_range w).bddAbove
  exact toTest (((size_bound d a).1.subset (show {x | Fits w x} ⊆ _ from
    fun _ u i => (u i).trans (t (mem_range_self _)))).image m.eval)

theorem rectMono (m : Scheme G d) (h : w ≤ v) : rect m w ⊆ rect m v := by
  have u : m.eval '' {x | Fits w x} ⊆ m.eval '' {x | Fits v x} :=
    image_mono fun _ p i => (p i).trans (h i)
  exact insert_subset_insert (union_subset_union u (inv_subset_inv.mpr u))

theorem rectBall (m : Scheme G d) (h : ∀ i, a ≤ w i) : ball m a ⊆ rect m w :=
  (image_mono (show {x | Size a x} ⊆ {x | Fits w x} from
    fun _ p i => (p i).trans (h i))).trans subset_close

def Cost (w : Width d) (k e : ℕ) (x : Vec d) :=
  ∀ i a, 2 ≤ a → Past w i a → (x i).natAbs ≤ k*w i + a^e

theorem Cost.prior (p : Cost w k e x) (t : 2 ≤ a) (h : Past w i a) :
    PriorSize (k*a+a^e) i x :=
  fun j l => (p j a t (h.prev l)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h j l)) _)

theorem Cost.high (p : Cost w k e x) (t : 2 ≤ a) (h : Through w i a) :
    (x i).natAbs ≤ k*a+a^e :=
  (p i a t h.past).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h _ le_rfl)) _)

namespace Estimate
variable (h : Estimate m e)
include h

theorem oneCost (u : g ∈ rect m w) : ∃ x, m.eval x = g ∧ Cost w 1 e x := by
  rcases u with rfl|⟨x,p,rfl⟩|u
  · exact ⟨0,m.unit,fun _ _ _ _ => Nat.zero_le _⟩
  · exact ⟨x,rfl,fun i _ _ _ => by rw [one_mul]; exact le_add_right (p i)⟩
  obtain ⟨x,p,v⟩ := mem_inv.mp u
  refine ⟨m.power (-1) x,by rw [m.powers,v,zpow_neg_one,inv_inv],?_⟩
  intro i a t r
  have b := h.absPower (x := x) (i := i) (n := -1) t
    (fun j l => (p j).trans (r j l)) (by omega)
  rw [Int.natAbs_neg,Int.natAbs_one] at b
  exact b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (p i)) _)

theorem cost (k : ℕ) : ∃ l : ℕ, ∀ w : Width d, ∀ g ∈ rect m w ^ k,
    ∃ x, m.eval x = g ∧ Cost w k l x := by
  induction k with
  | zero =>
    refine ⟨1,fun w g u => ⟨0,?_,fun _ _ _ _ => Nat.zero_le _⟩⟩
    rw [pow_zero] at u
    exact m.unit.trans (mem_one.mp u).symm
  | succ k ih =>
    obtain ⟨l,z⟩ := ih
    let B (a : ℕ) := (k*a+a^l)+(a+a^e)
    have b : Controlled B :=
      (((Controlled.const k).mul .id).add (Controlled.id.power l)).add
        (Controlled.id.add (Controlled.id.power e))
    obtain ⟨j,t⟩ := ((Controlled.id.power l).add (Controlled.id.power e)).add (b.power e)
    refine ⟨j,?_⟩
    intro w g u
    rw [pow_succ] at u
    obtain ⟨g,hg,r,hr,rfl⟩ := mem_mul.mp u
    obtain ⟨x,rfl,p⟩ := z _ _ hg
    obtain ⟨y,rfl,q⟩ := h.oneCost hr
    refine ⟨_,m.product x y,?_⟩
    intro i a ha h₁
    have s : 2 ≤ B a := by unfold B; omega
    have r₁ := (p.prior ha h₁).mono (Nat.le_add_right _ (a+a^e))
    have r₂ := q.prior ha h₁
    rw [one_mul] at r₂
    have f := h.absMult s r₁ (r₂.mono (Nat.le_add_left _ _))
    have v := p i a ha h₁
    have v' := q i a ha h₁
    rw [one_mul] at v'
    have oj : a^l+a^e+(B a)^e ≤ a^j := t _ ha
    rw [Nat.succ_mul]
    omega

end Estimate

def Light (w : Width d) (k : ℕ) (x : Vec d) :=
  ∀ i a, 2 ≤ a → Through w i a → (x i).natAbs ≤ a^k

theorem Light.prior (p : Light w k x) (t : 2 ≤ a) (h : Past w i a) :
    PriorSize (a^k) i x := fun j l => p j _ t (h.down l)

theorem Light.global (p : Light w k x) (t : 2 ≤ a) (h : ∀ i, w i ≤ a) :
    Size (a^k) x := fun i => p i _ t (fun j _ => h j)

theorem Scheme.light (m : Scheme G d) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ w : Width d, ∀ g ∈ rect m w ^ n, ∃ x, m.eval x = g ∧ Light w k x := by
  obtain ⟨_,h⟩ := estimate m
  obtain ⟨l,p⟩ := h.cost n
  obtain ⟨k,v⟩ := ((Controlled.const n).mul .id).add (Controlled.id.power l)
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro w g hg
  obtain ⟨x,rfl,b⟩ := p w g hg
  exact ⟨x,rfl,fun _ a t h => (b.high t h).trans ((v a t).trans (power_up t (Nat.le_succ _)))⟩

theorem Scheme.enlarge (m : Scheme G d) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ w v : Width d, (∀ i, 2 ≤ w i) →
      (∀ i, Through w i (w i)) → (∀ i, w i ^ k ≤ v i) → rect m w ^ n ⊆ rect m v := by
  obtain ⟨k,p,b⟩ := m.light n
  refine ⟨k,p,fun w v u t h g e => ?_⟩
  obtain ⟨x,rfl,l⟩ := b w g e
  exact fitMem m (fun i => (l i _ (u i) (t i)).trans (h i))

theorem Scheme.rectRate (m : Scheme G d) :
    ∃ k : ℕ, 0 < k ∧ ∀ a : ℕ, 2 ≤ a → ∀ w : Width d, (∀ i, w i ≤ a) →
      rect m w ⊆ ball m (a^k) ∧ (rect m w).ncard ≤ a^k := by
  obtain ⟨l,p,q⟩ := m.light 1
  obtain ⟨j,t⟩ := (((Controlled.const 2).mul (Controlled.id.power l)).add (.const 1)).power d
  refine ⟨max l j,p.trans_le (le_max_left _ _),?_⟩
  intro a ha w h
  have inc : rect m w ⊆ ball m (a^l) := by
    intro g hg
    obtain ⟨x,rfl,v⟩ := q w g (by rwa [pow_one])
    exact ⟨_,v.global ha h,rfl⟩
  have v := size_bound d (a^l)
  exact ⟨inc.trans (ball_mono (power_up ha (le_max_left _ _))),
    (ncard_le_ncard inc (v.1.image _)).trans ((ncard_image_le v.1).trans
      (v.2.trans ((t a ha).trans (power_up ha (le_max_right _ _)))))⟩

end Weiss.Box
