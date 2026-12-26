import BoundedCoordinates1639

/-! Integer coordinates of the factorial levels in the small divisible
group. On disjoint pieces the leading coefficient is chosen primitive. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {A : B → AddSubgroup (SmallDivisible κ)}
  {S T : Set (B × SmallDivisible κ)} {x y : SmallDivisible κ} {n : ℕ} {i : Slot κ}

def level (A : B → AddSubgroup (SmallDivisible κ)) (n : ℕ) (p : B) :=
  A p ⊓ (integerLattice κ).range.comap (n • AddMonoidHom.id (SmallDivisible κ))

theorem level_anti (ha : Antitone A) (n : ℕ) : Antitone (level A n) :=
  fun _ _ h => inf_le_inf_right _ (ha h)

omit [CompleteBooleanAlgebra B] in
theorem level_mem : x ∈ level A n p ↔ x ∈ A p ∧ n • x ∈ (integerLattice κ).range := Iff.rfl

def before (n : ℕ) (i : Slot κ) (x : SmallDivisible κ) : Prop :=
  ∀ j, i < j → (n • x) j = 0

def leading (n : ℕ) (i : Slot κ) (x : SmallDivisible κ) (d : ℤ) : Prop :=
  before n i x ∧ (n • x) i = integerAtom d

theorem zero_coeff {a : ℤ} : integerAtom.{u} a = 0 ↔ a = 0 :=
  ⟨fun h => integerAtom_injective (h.trans integerAtom.map_zero.symm),
    fun h => h.symm ▸ integerAtom.map_zero⟩

omit [CompleteBooleanAlgebra B] in
theorem leading.exists (hx : x ∈ level A n p) (hb : before n i x) :
    ∃ k : ℤ, leading n i x k := by
  obtain ⟨f,hf⟩ := (level_mem.mp hx).2
  exact ⟨f i,hb,congrArg (fun g : SmallDivisible κ => g i) hf.symm⟩

theorem leading.neg {a : ℤ} (h : leading n i x a) : leading n i (-x) (-a) := by
  refine ⟨fun j hj => ?_,?_⟩
  · rw [smul_neg,Finsupp.neg_apply,h.1 j hj,neg_zero]
  rw [smul_neg,Finsupp.neg_apply,h.2,map_neg]

theorem leading.reduce {a d : ℤ} (h : leading n i x a) (g : leading n i y d) :
    leading n i (x - (a/d) • y) (a%d) := by
  refine ⟨fun j hj => ?_,?_⟩
  · rw [smul_sub,smul_comm n,Finsupp.sub_apply,Finsupp.smul_apply (a/d),h.1 j hj,g.1 j hj,
      smul_zero,sub_zero]
  rw [smul_sub,smul_comm n,Finsupp.sub_apply,Finsupp.smul_apply (a/d),h.2,g.2,← map_zsmul,
    ← map_sub,zsmul_eq_mul,Int.cast_id,mul_comm,sub_eq_of_eq_add (Int.emod_add_mul_ediv a d).symm]

def Pivot (A : B → AddSubgroup (SmallDivisible κ)) (n : ℕ) (i : Slot κ)
    (z : B × SmallDivisible κ) : Prop :=
  ⊥ < z.1 ∧ z.2 ∈ level A n z.1 ∧ ∃ d : ℕ, 0 < d ∧ leading n i z.2 d ∧
    ∀ s, ⊥ < s → s ≤ z.1 → ∀ y ∈ level A n s, ∀ k : ℕ, 0 < k → leading n i y k → d ≤ k

theorem Pivot.top (h : Pivot A n i (p,x)) : before n i x ∧ (n • x) i ≠ 0 := by
  obtain ⟨d,hd,hx,-⟩ := h.2.2
  exact ⟨hx.1,fun e => (Int.natCast_ne_zero.mpr hd.ne') (zero_coeff.mp (hx.2.symm.trans e))⟩

theorem Pivot.unique {j : Slot κ} {z : B × SmallDivisible κ}
    (hi : Pivot A n i z) (hj : Pivot A n j z) : i = j := by
  obtain ⟨p,x⟩ := z
  exact le_antisymm (le_of_not_gt fun h => hi.top.2 (hj.top.1 i h))
    (le_of_not_gt fun h => hj.top.2 (hi.top.1 j h))

theorem pivot_exists (hp : ⊥ < p) (hx : x ∈ level A n p)
    (hb : before n i x) (hne : (n • x) i ≠ 0) :
    ∃ z, Pivot A n i z ∧ z.1 ≤ p := by
  classical
  let P (m : ℕ) := 0 < m ∧ ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ y ∈ level A n q, leading n i y m
  obtain ⟨a,ha⟩ := leading.exists hx hb
  have h₀ : a ≠ 0 := fun h => hne (ha.2.trans (zero_coeff.mpr h))
  have h : ∃ m, P m := by
    refine ⟨a.natAbs,Int.natAbs_pos.mpr h₀,p,hp,le_rfl,?_⟩
    rw [Int.natCast_natAbs]
    rcases le_total 0 a with e|e
    · rw [abs_of_nonneg e]; exact ⟨x,hx,ha⟩
    rw [abs_of_nonpos e]
    exact ⟨-x,(level A n p).neg_mem hx,ha.neg⟩
  obtain ⟨hd,q,hq,hqp,y,hy,he⟩ := Nat.find_spec h
  exact ⟨(q,y),⟨hq,hy,Nat.find h,hd,he,fun _ hs hsq _ hv k hk hl =>
    Nat.find_min' h ⟨hk,_,hs,hsq.trans hqp,_,hv,hl⟩⟩,hqp⟩

theorem Pivot.divide (ha : Antitone A) (hp : ⊥ < p) (h : Pivot A n i (q,y)) (hpq : p ≤ q)
    (hx : x ∈ level A n p) (hb : before n i x) :
    ∃ z : ℤ, x - z • y ∈ level A n p ∧ ∀ j, i ≤ j → (n • (x - z • y)) j = 0 := by
  obtain ⟨a,ha'⟩ := leading.exists hx hb
  obtain ⟨d,hd,hl,hm⟩ := h.2.2
  have h₀ : (0 : ℤ) < d := Int.natCast_pos.mpr hd
  have hv := ha'.reduce hl
  have he := (level A n p).sub_mem hx ((level A n p).zsmul_mem (level_anti ha n hpq h.2.1) (a/d))
  refine ⟨a/d,he,fun j hj => ?_⟩
  rcases hj.eq_or_lt with rfl|ht
  · rw [hv.2,zero_coeff]
    by_contra hn
    have hl' := Int.emod_nonneg a h₀.ne'
    have hv' := Int.emod_lt_of_pos a h₀
    have hc := hm p hp hpq _ he (a%d).toNat (by omega) (by rw [Int.toNat_of_nonneg hl'];exact hv)
    omega
  exact hv.1 _ ht

end IU1639.NamedGroup.Middle
