module

public import Erase
public import Residual

/-!
Controlled domains of a stabilizer chart and the precise ambient
barrier interface. All sets in a finite tube have uniform correction
lists. No extension of the chart section to a homomorphism is used.
-/

@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set Multiplicative
open scoped Pointwise

variable {G Q X : Type*} [Group G] [Group Q] [MulAction G X]
  {K : Subgroup G} {Y A B : Set X} {c : Chart K Y Q} {S R : Set G}
  {x y : X} {g h t : G}

def Covered (c : Chart K Y Q) (A : Set X) :=
  ∃ R : Set G, R.Finite ∧ R ⊆ (c.L : Set G) ∧ A ⊆ tube R Y

theorem home (c : Chart K Y Q) : Covered c Y :=
  ⟨{1},finite_singleton _,singleton_subset_iff.mpr c.L.one_mem,
    fun x hx => ⟨x,hx,1,rfl,one_smul _ x⟩⟩

namespace Covered

theorem sub (u : Covered c A) (s : B ⊆ A) : Covered c B := by
  obtain ⟨R,f,l,w⟩ := u
  exact ⟨R,f,l,s.trans w⟩

theorem grow (u : Covered c A) (f : S.Finite) (l : S ⊆ (c.L : Set G)) :
    Covered c (tube S A) := by
  obtain ⟨R,d,m,w⟩ := u
  refine ⟨_,f.mul d,sub_mul l m,?_⟩
  rw [tube_mul]
  exact tube_mono Subset.rfl w

theorem unique (u : Covered c A) (hx : x ∈ A) (hg : g ∈ c.L) (hh : h ∈ c.L)
    (e : g • x = h • x) : c.δ g = c.δ h := by
  obtain ⟨_,_,m,w⟩ := u
  obtain ⟨z,hz,r,hr,rfl⟩ := w hx
  have a := c.unique hz (c.L.mul_mem hg (m hr)) (c.L.mul_mem hh (m hr))
    (by rwa [mul_smul,mul_smul])
  rw [c.mul _ hg _ (m hr),c.mul _ hh _ (m hr)] at a
  exact mul_right_cancel a

theorem stay (u : Covered c A) (hx : x ∈ A) (hy : g • x ∈ A) : g ∈ c.L := by
  obtain ⟨_,_,m,w⟩ := u
  obtain ⟨z,hz,r,hr,rfl⟩ := w hx
  obtain ⟨a,ha,s,hs,e⟩ := w hy
  have v := c.stay z hz (s⁻¹ * (g*r)) (by rw [mul_smul,mul_smul,← e,inv_smul_smul]; exact ha)
  have b := c.L.mul_mem (c.L.mul_mem (m hs) v) (c.L.inv_mem (m hr))
  rwa [mul_inv_cancel_left,mul_inv_cancel_right] at b

theorem correct [K.Normal] (u : Covered c A) (f : S.Finite) :
    ∃ F : Set G, Test F ∧ F ⊆ (K : Set G) ∧
      ∀ g ∈ S, g ∈ c.L → c.δ g = 1 → ∀ x ∈ A, Step F x (g • x) := by
  obtain ⟨R,d,m,w⟩ := u
  have each (g r : G) : ∃ k ∈ K, g ∈ c.L → c.δ g = 1 → r ∈ c.L →
      ∀ x ∈ Y, k • (r • x) = g • (r • x) := by
    by_cases e : g ∈ c.L ∧ c.δ g = 1 ∧ r ∈ c.L
    · obtain ⟨a,b,l⟩ := e
      obtain ⟨k,p,v⟩ := c.pinch (r⁻¹*(g*r))
        (c.L.mul_mem (c.L.inv_mem l) (c.L.mul_mem a l))
        (by rw [c.mul _ (c.L.inv_mem l) _ (c.L.mul_mem a l),c.inv l,
          c.mul _ a _ l,b,one_mul,inv_mul_cancel])
      refine ⟨MulAut.conj r k,(Subgroup.mem_normalizer_iff.mp (Window.norm _) k).mp p,
        fun _ _ _ z hz => ?_⟩
      rw [MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,← v z hz,
        mul_smul,smul_inv_smul,mul_smul]
    exact ⟨1,K.one_mem,fun a b l => (e ⟨a,b,l⟩).elim⟩
  choose k hk eq using each
  let D := (fun p : G × G => k p.1 p.2) '' (S ×ˢ R)
  refine ⟨closeTest D,toTest ((f.prod d).image _),close_sub ?_,?_⟩
  · rintro _ ⟨⟨g,r⟩,_,rfl⟩
    exact hk g r
  intro g hg l v x hx
  obtain ⟨z,hz,r,hr,rfl⟩ := w hx
  exact ⟨_,subset_close ⟨(g,r),⟨hg,hr⟩,rfl⟩,eq g r l v (m hr) z hz⟩

end Covered

theorem deltaPow (ht : t ∈ c.L) (i : ℤ) : c.δ (t^i) = c.δ t ^ i := by
  let f : c.L →* Q := ⟨⟨fun a => c.δ a,c.one⟩,fun a b => c.mul _ a.property _ b.property⟩
  exact map_zpow f (⟨t,ht⟩ : c.L) i

variable [MeasurableSpace X]

/-- The order of quantifiers here matters. The count must be planned
for an entire finitely generated subgroup before either the actual
horizontal subtest or the ambient test is specified. -/
def Barrier (c : Chart K Y Q) :=
  ∀ F : Set G, Test F → F ⊆ (K : Set G) → ∃ q : ℕ,
    ∀ S : Set G, Test S → S ⊆ (Subgroup.closure F : Set G) →
    ∀ A : Set X, MeasurableSet A → Covered c A → ∀ T : Set G, Test T →
      ∃ Z : Set X, Good T q Z ∧ ∃ m, Small S (A ∩ Z) m

theorem Barrier.fix (b : Barrier c) (hs : Test S) (sk : S ⊆ (K : Set G)) :
    ∃ q : ℕ, ∀ A : Set X, MeasurableSet A → Covered c A → ∀ T : Set G, Test T →
      ∃ Z : Set X, Good T q Z ∧ ∃ m, Small S (A ∩ Z) m := by
  obtain ⟨q,v⟩ := b S hs sk
  exact ⟨q,v S hs Subgroup.subset_closure⟩

theorem shiftColors [Countable Q] (p : Q) (np : p ≠ 1) :
    ∃ f : Q → Fin 3, ∀ x, f x ≠ f (p*x) := by
  let : MeasurableSpace Q := ⊤
  have : DiscreteMeasurableSpace Q := ⟨fun _ => trivial⟩
  have a : BorelAction Q Q := fun _ => measurable_of_countable _
  have t := toTest (finite_singleton p)
  have b (x : Q) (_ : x ∈ (univ : Set Q)) :
      {y | y ∈ (univ : Set Q) ∧ Adj (closeTest {p}) x y}.ncard ≤ 2 := by
    apply le_trans (b := ({p*x,p⁻¹*x} : Set Q).ncard)
    · apply ncard_le_ncard _ ((finite_singleton _).insert _)
      rintro y ⟨_,⟨g,h,rfl⟩,ne⟩
      rcases h with rfl|h|h
      · exact (ne (one_smul _ _).symm).elim
      · rw [mem_singleton_iff.mp h]
        exact .inl rfl
      rw [inv_eq_iff_eq_inv.mp (mem_singleton_iff.mp (mem_inv.mp h))]
      exact .inr rfl
    simpa using ncard_insert_le (p*x) ({p⁻¹*x} : Set Q)
  obtain ⟨f,_,h⟩ := (a.adj t).color MeasurableSet.univ b
  exact ⟨f,fun x => h x (mem_univ _) _ (mem_univ _)
    ⟨⟨p,subset_close rfl,rfl⟩,fun e => np (mul_right_cancel (e.symm.trans (one_mul x).symm))⟩⟩

variable [Countable G] [StandardBorelSpace X] [Countable Q]

/-- An anchor is selected inside the controlled part of each guard.
Transporters to the anchor can be nonunique. Their images agree. -/
theorem localColor (ha : BorelAction G X) (ma : MeasurableSet A) (cov : Covered c A)
    {p : Q} (np : p ≠ 1) {E : X → X → Prop}
    (edge : ∀ x y, E x y → ∃ g ∈ c.L, c.δ g = p ∧ g • x = y) :
    OnGuards G E A 3 := by
  obtain ⟨f,hf⟩ := shiftColors p np
  intro S R hs r
  let L (x y) := R x y ∧ y ∈ A
  obtain ⟨a,m,b,e⟩ := ha.pick (L := L) hs ma (r.borel.and (measurable_snd ma))
    (fun v => r.visible v.1) (fun x hx => ⟨x,r.refl x,hx⟩)
  have poss (x) : ∃ g : G, x ∈ A → g ∈ c.L ∧ g • a x = x := by
    by_cases hx : x ∈ A
    · obtain ⟨g,_,h⟩ := r.visible (r.symm (b x hx).1)
      exact ⟨g,fun _ => ⟨cov.stay (b x hx).2 (h.symm ▸ hx),h⟩⟩
    exact ⟨1,fun j => (hx j).elim⟩
  obtain ⟨d,md,u,_⟩ := chooseCode (P := fun x g => x ∈ A → g ∈ c.L ∧ g • a x = x)
    (fun g => Borel.imp ma ((borel_const _).and
      (borel_equal.pull ((ha g).comp m) measurable_id))) poss
  refine ⟨_,md.map (fun g => f (c.δ g)),?_⟩
  rintro x hx y hy ⟨w,v⟩
  obtain ⟨g,hg,q,t⟩ := edge _ _ w
  have z : a x = a y := e _ hx _ hy fun _ =>
    ⟨fun u => ⟨r.trans (r.symm v) u.1,u.2⟩,fun u => ⟨r.trans v u.1,u.2⟩⟩
  have l := cov.unique (b x hx).2 (u y hy).1 (c.L.mul_mem hg (u x hx).1)
    (by rw [mul_smul,(u x hx).2,t,z,(u y hy).2])
  rw [c.mul _ hg _ (u x hx).1,q] at l
  change f (c.δ (d x)) ≠ f (c.δ (d y))
  rw [l]
  exact hf _

end Weiss.Ordered
