module

public import LocalCV

/-!
Representatives of finite parts, local names, and the priority order on
lists of charts. A representative is only a name in the orbit. Distinct
lists can overlap, and neither of the two partitions refines the other.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
    {D : Alphabet G} {A B : Set X} {x y : X} {S T : Set G} {k m n q : ℕ}

theorem countStep (h : S.Finite) (x : X) : AtMost {y | Step S x y} S.ncard :=
  ⟨h.image (fun g => g • x),ncard_image_le h⟩

variable [MeasurableSpace X]

/-- A finite-valued Borel name, injective on each prescribed neighborhood. -/
structure Names (S : Set G) (X : Type*) [MulAction G X] [MeasurableSpace X] where
  size : ℕ
  tag : X → Fin size
  borel : Fibers tag
  sep : ∀ {x y z}, Step S x y → Step S x z → tag y = tag z → y = z

theorem names [Countable G] [StandardBorelSpace X] (ha : BorelAction G X) (h : S.Finite) :
    Nonempty (Names S X) := by
  let T := closeTest (S*S⁻¹)
  have ht : Test T := toTest (h.mul h.inv)
  have d (x : X) (_ : x ∈ (univ : Set X)) :
      {y | y ∈ univ ∧ Adj T x y}.ncard ≤ T.ncard :=
    ((countStep ht.fin x).sub (fun _ w => w.2.1)).2
  obtain ⟨p,b,r⟩ := (ha.adj ht).color MeasurableSet.univ d
  exact ⟨_,p,b,fun {_ _ _} a c e =>
    by_contra fun u => r _ (mem_univ _) _ (mem_univ _) ⟨(c.comp a.flip).mono subset_close,u⟩ e⟩

structure Tile (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] where
  cut : X → X
  measurable : Measurable cut
  width : Set G
  test : Test width
  near : ∀ x, Step width x (cut x)

def Tile.size (P : Tile G X) := P.width.ncard

theorem Tile.pos (P : Tile G X) : 0 < P.size := P.test.size

theorem Tile.bound (P : Tile G X) (z : X) :
    AtMost {x | P.cut x = z} P.size := by
  apply (countStep P.test.fin z).sub
  rintro x (rfl : P.cut x = z)
  exact (P.near x).symm P.test

def Tile.Keeps (P : Tile G X) (S : Set G) (A : Set X) :=
  ∀ x ∈ A, ∀ y ∈ A, Step S x y → P.cut x = P.cut y

theorem tile [Countable G] [StandardBorelSpace X] (ha : BorelAction G X)
    (ma : MeasurableSet A) (ht : Test S) (b : Small S A m) :
    ∃ P : Tile G X, P.width = S^m ∧ P.Keeps S A := by
  let L (x y) := x = y ∨ Reach S A x y
  have v : Visible (S^m) L := by
    rintro x y (rfl|e)
    · exact (ht.pow _).refl x
    exact b.step ht e
  have r : Equivalence L := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro _ _ (rfl|h)
      · exact .inl rfl
      exact .inr (h.symm ht)
    rintro _ _ _ (rfl|s) u
    · exact u
    rcases u with rfl|u
    · exact .inr s
    exact .inr (s.trans u)
  obtain ⟨f,u,h,e⟩ := ha.pick (L := L) (ht.pow m) MeasurableSet.univ
    (Borel.or borel_equal (ha.reach S ma)) v (fun x _ => ⟨x,.inl rfl⟩)
  refine ⟨⟨f,u,S^m,ht.pow m,fun x => v (h x (mem_univ _))⟩,rfl,?_⟩
  intro x hx y hy st
  have a : L x y := .inr ((Reach.refl hx).tail st hy)
  exact e x (mem_univ _) y (mem_univ _) (fun _ => ⟨r.trans (r.symm a),r.trans a⟩)

def InRange (q : ℕ) (i : ℤ) := -(q : ℤ) ≤ i ∧ i ≤ q

structure Board (D : Alphabet G) (A : Set X) (q : ℕ) (P Q : Tile G X) where
  chart : ℤ → X → X
  meas : ∀ i, Measurable (chart i)
  R : Set G
  fin : R.Finite
  near : ∀ i, InRange q i → ∀ x, Step R x (chart i x)
  distinct : ∀ x ∈ A, ∀ i j, InRange q i → InRange q j → chart i x = chart j x → i = j
  shift : ∀ x ∈ A, ∀ g h, Word D (2*q) h g → g • x ∈ A →
    ∀ i, InRange q i → InRange q (i+h) → chart i (g • x) = chart (i+h) x
  part : ∀ x ∈ A, ∀ y ∈ A, P.cut x = P.cut y → ∀ i, InRange q i → chart i x = chart i y
  row : ∀ x ∈ A, ∀ y ∈ A, ∀ g h, Word D (2*q) h g →
    Q.cut (g • x) = Q.cut (g • y) → ∀ i, InRange q i → chart i x = chart i y

variable {P Q : Tile G X}

namespace Board

variable (b : Board D A q P Q)

def SameList (x y : X) := ∀ i, InRange q i → b.chart i x = b.chart i y

theorem center {b : Board D A q P Q} (a : b.SameList x y) : b.chart 0 x = b.chart 0 y :=
  a _ (by unfold InRange;omega)

def W := P.width * b.R⁻¹

theorem Wfin : b.W.Finite := P.test.fin.mul b.fin.inv

theorem named {i : ℤ} (h : InRange q i) (x : X) :
    Step b.W (b.chart i x) (P.cut x) := (P.near x).comp (b.near i h x).flip

theorem small {i : ℤ} (h : InRange q i) (z : X) :
    {x | b.chart i x = z}.Finite := by
  refine (countStep b.fin.inv z).1.subset ?_
  rintro x (rfl : b.chart i x = z)
  exact (b.near i h x).flip

theorem fibers (j : ℤ) (N : Names b.R X) :
    Fibers (fun x => (N.tag (b.chart j x)).val) :=
  (N.borel.comp (b.meas _)).map Fin.val

abbrev Ix (q : ℕ) := ↥(Icc (-(q : ℤ)) (q : ℤ))

instance (q : ℕ) : Nonempty (Ix q) := ⟨⟨0,by simp⟩⟩

def val (N : Names b.R X) (i : ℤ) (x : X) := (N.tag (b.chart i x)).val

theorem unique (N : Names b.R X) (hx : x ∈ A) {i j : ℤ} (hi : InRange q i)
    (hj : InRange q j) (h : b.val N i x = b.val N j x) : i = j :=
  b.distinct x hx i j hi hj (N.sep (b.near _ hi x) (b.near _ hj x) (Fin.ext h))

structure Peak (N : Names b.R X) where
  index : X → Ix q
  borel : Fibers index
  top : ∀ x : X, ∀ i, InRange q i → b.val N i x ≤ b.val N (index x) x

theorem peak (N : Names b.R X) : Nonempty (b.Peak N) := by
  let cmp (x : X) (j : Ix q) := ∀ i : Ix q, b.val N i x ≤ b.val N j x
  have hi (j) : Fibers (fun x => b.val N j x) := b.fibers j N
  have m (j) : Borel fun x => cmp x j :=
    borel_all fun i : Ix q => by
      refine (((hi i).pair (hi j)).map (fun p => decide (p.1 ≤ p.2)) true).congr ?_
      intro x
      simp
  have ex (x) : ∃ j, cmp x j := by
    obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ
      (fun i : Ix q => b.val N i x) Finset.univ_nonempty
    exact ⟨j,fun i => h i (Finset.mem_univ _)⟩
  obtain ⟨f,h,u,_⟩ := chooseCode m ex
  exact ⟨f,h,fun x i a => u x ⟨i,a⟩⟩

variable {b : Board D A q P Q} {N : Names b.R X}

namespace Peak

variable (p : b.Peak N)

def atCenter (x : X) := (p.index x).val = 0

theorem sameIndex (hx : x ∈ A) (s : b.SameList x y) : p.index x = p.index y := by
  have key (j : Ix q) : b.val N j x = b.val N j y := by
    unfold val
    rw [s _ j.property]
  apply Subtype.ext
  apply b.unique N hx (p.index x).property (p.index y).property
  exact le_antisymm ((key _).le.trans ((p.top y _ (p.index x).property).trans (key _).ge))
    (p.top x _ (p.index y).property)

def priority (x : X) := b.val N (p.index x) x

def rank (x : X) := p.priority x * (q+1) + (q - (p.index x).val.natAbs)

theorem rankBound (x : X) : p.rank x < N.size * (q+1) := by
  have h : p.priority x + 1 ≤ N.size := (N.tag _).isLt
  have k := Nat.mul_le_mul_right (q+1) h
  rw [Nat.add_mul,one_mul] at k
  unfold rank
  omega

theorem rankBorel : Fibers p.rank := by
  have m : Fibers p.priority := by
    intro v
    exact (borel_ex fun j : Ix q => (p.borel j).and (b.fibers j N v)).congr
      fun x => by simp [priority,val]
  exact (m.pair p.borel).map fun a => a.1 * (q+1) + (q - a.2.val.natAbs)

theorem rankSame (hx : x ∈ A) (s : b.SameList x y) : p.rank x = p.rank y := by
  unfold rank priority val
  rw [p.sameIndex hx s,s _ (p.index y).property]

def points (e : ℤ) (x : X) := (e = 1 ∧ 0 < (p.index x).val) ∨
    (e = -1 ∧ (p.index x).val < 0)

theorem pointBorel (e : ℤ) : Borel (p.points e) := by
  let h (j : Ix q) := (e = 1 ∧ 0 < j.val) ∨ (e = -1 ∧ j.val < 0)
  exact (borel_ex fun j => (p.borel j).and (borel_const (h j))).congr
    fun _ => by simp [points,h]

theorem rises (hx : x ∈ A) {g : G} {e : ℤ} (w : Word D (2*q) e g)
    (hy : g • x ∈ A) (sign : p.points e x) : p.rank x < p.rank (g • x) := by
  let i := (p.index x).val
  have hi : InRange q i := (p.index x).property
  have hj : InRange q (i-e) := by unfold InRange at *; unfold points at sign; dsimp [i] at *; omega
  have d : (i-e).natAbs < i.natAbs := by unfold points at sign; dsimp [i]; omega
  have eq := b.shift _ hx g e w hy _ hj (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at eq
  have v : b.val N (i-e) (g • x) = p.priority x := by
    unfold val
    rw [eq]
    rfl
  have h : p.priority x ≤ p.priority (g • x) :=
    v.ge.trans (p.top _ _ hj)
  rcases h.eq_or_lt with a|a
  · have j := b.unique N hy hj (p.index (g • x)).property (v.trans a)
    have f : i.natAbs ≤ q := by unfold InRange at hi; omega
    unfold rank
    rw [a,← j]
    change _ + (q-i.natAbs) < _
    omega
  have k := Nat.mul_le_mul_right (q+1) (show p.priority x + 1 ≤ p.priority (g • x) from a)
  rw [Nat.add_mul,one_mul] at k
  unfold rank
  omega

theorem atCenterBorel : Borel p.atCenter :=
  (p.borel.map Subtype.val) 0

end Peak
end Board
end Weiss.Ordered
end
end
