module

public import Transport

/-!
Assemble the three removals. The last horizontal test includes all
required conjugates of pairs in both earlier tiles, whether or not
the words in the conjugations describe walks inside the domain.
-/
@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set
open scoped Pointwise

variable {G Q X : Type*} [Group G] [Group Q] [MulAction G X]
  {K : Subgroup G} [K.Normal] {Y A B : Set X} {c : Chart K Y Q} {S R : Set G}
  {x y : X} {g t : G} {D : Alphabet G} {n q : ℕ} {i j : ℤ}
  [MeasurableSpace X] {P U C : Tile G X}

theorem Tile.restrict (h : P.Keeps S A) (s : B ⊆ A) : P.Keeps S B :=
  fun _ hx _ hy => h _ (s hx) _ (s hy)

structure Third (D : Alphabet G) (q : ℕ) (P U : Tile G X) (t : G) (R S : Set G) : Prop where
  shifts : ∀ i, InRange q i → t^i ∈ R
  align : ∀ g h, Word D (2*q) h g → ∀ i, InRange q i → InRange q (i+h) →
    t^i*g*(t^(i+h))⁻¹ ∈ S
  first : ∀ x y, P.cut x = P.cut y → ∀ i, InRange q i → Step S (t^i • x) (t^i • y)
  second : ∀ x y g h, Word D (2*q) h g → U.cut (g • x) = U.cut (g • y) →
    ∀ i, InRange q i → Step S (t^i • x) (t^i • y)

namespace Request
variable (r : Request c t D)
include r

theorem third (q : ℕ) (p : P.width ⊆ (K : Set G)) (u : U.width ⊆ (K : Set G)) :
    ∃ R S, Test R ∧ R ⊆ (c.L : Set G) ∧ Test S ∧ S ⊆ (K : Set G) ∧
      Third D q P U t R S := by
  let R := closeTest ((fun i : ℤ => t^i) '' Icc (-(q:ℤ)) q)
  have ht : Test R := toTest ((finite_Icc _ _).image _)
  have l : R ⊆ (c.L : Set G) := close_sub (by
    rintro _ ⟨i,_,rfl⟩
    exact c.L.zpow_mem r.inside _)
  have a (i : ℤ) (h : InRange q i) : t^i ∈ R := subset_close (mem_image_of_mem _ h)
  let W := moves (D^(2*q))
  have f : W.Finite := (moveTest (r.test.pow _)).fin
  let V := P.width^2 ∪ ⋃ g ∈ W, twist g⁻¹ (U.width^2)
  have v : V.Finite := (P.test.pow _).fin.union
    (f.biUnion fun g _ => ((U.test.pow _).twist _).fin)
  have vk : V ⊆ (K : Set G) := by
    apply union_subset (sub_pow p _)
    intro g hg
    obtain ⟨w,_,m⟩ := mem_iUnion₂.mp hg
    exact sub_twist (sub_pow u _) (Window.norm _) m
  let S := closeTest ((R*W*R ∩ (K : Set G)) ∪ ⋃ s ∈ R, twist s V)
  have hs : Test S := toTest ((((ht.fin.mul f).mul ht.fin).inter_of_left _).union
    (ht.fin.biUnion fun _ _ => v.image _))
  have sk : S ⊆ (K : Set G) := by
    apply close_sub
    apply union_subset inter_subset_right
    intro g hg
    obtain ⟨w,_,m⟩ := mem_iUnion₂.mp hg
    exact sub_twist vk (Window.norm _) m
  have tr {x y : X} (e : Step V x y) (i : ℤ) (hi : InRange q i) :
      Step S (t^i • x) (t^i • y) :=
    (e.twist _).mono fun _ h => subset_close (.inr (mem_iUnion₂.mpr ⟨_,a _ hi,h⟩))
  refine ⟨R,S,ht,l,hs,sk,a,?_,?_,?_⟩
  · intro g h w i b d
    have wg : g ∈ W := ⟨_,w,rfl⟩
    exact subset_close (.inl ⟨mul_mem_mul (mul_mem_mul (a _ b) wg) (ht.inv (a _ d)),r.align w i⟩)
  · exact fun _ _ e => tr ((P.across e).mono subset_union_left)
  intro x y g h w e
  have d := (U.across e).twist g⁻¹
  rw [inv_smul_smul,inv_smul_smul] at d
  exact tr (d.mono fun _ z => .inr (mem_iUnion₂.mpr ⟨g,⟨_,w,rfl⟩,z⟩))

theorem board (ha : BorelAction G X) (cov : Covered c A) (ord : ¬IsOfFinOrder (c.δ t))
    (f : R.Finite) (v : Third D q P U t R S) (ck : C.width ⊆ (K : Set G))
    (ok : C.Keeps S B) (see : tube R A ⊆ B) : Nonempty (Board D A q P U) := by
  have inside (x : X) (hx : x ∈ A) (i : ℤ) (hi : InRange q i) :
      t^i • x ∈ B := see ⟨x,hx,_,v.shifts _ hi,rfl⟩
  refine ⟨fun i x => C.cut (t^i • x),fun i => C.measurable.comp (ha _),
    C.width * R,C.test.fin.mul f,fun i hi x => (C.near _).comp ⟨_,v.shifts _ hi,rfl⟩,
    ?_,?_,?_,?_⟩
  · intro x hx i j _ _ e
    obtain ⟨g,hg,s⟩ := C.across e
    obtain ⟨l,d⟩ := c.ker _ (sub_pow ck 2 hg)
    have a := c.L.zpow_mem r.inside i
    have b := cov.unique hx (c.L.mul_mem l a) (c.L.zpow_mem r.inside j)
      ((mul_smul g (t^i) x).trans s)
    rw [c.mul _ l _ a,d,one_mul,deltaPow r.inside,deltaPow r.inside] at b
    exact injective_zpow_iff_not_isOfFinOrder.mpr ord b
  · intro x hx g h w u i hi hj
    symm
    exact ok _ (inside _ hx _ hj) _ (inside _ u _ hi)
      ⟨_,v.align _ _ w _ hi hj,by rw [mul_smul,inv_smul_smul,mul_smul]⟩
  · exact fun x hx y hy e i hi =>
      ok _ (inside _ hx _ hi) _ (inside _ hy _ hi) (v.first x y e i hi)
  exact fun x hx y hy g h w e i hi =>
    ok _ (inside _ hx _ hi) _ (inside _ hy _ hi) (v.second x y g h w e i hi)

variable [Countable G] [StandardBorelSpace X] [Countable Q]

theorem lastRemoval (ha : BorelAction G X) (ma : MeasurableSet A) (cov : Covered c A)
    (bar : Barrier c) (ord : ¬IsOfFinOrder (c.δ t))
    (p : P.width ⊆ (K : Set G)) (u : U.width ⊆ (K : Set G))
    (kp : P.Keeps (returns D (radiusFor (alphabetSize D))) A)
    (ku : U.Keeps (returns D (radiusFor (finalCount D P.size))) A) :
    Colorable (Arc D 1) A 38560 := by
  obtain ⟨q,pos,endCost,room⟩ := planLength D P.size U.size
  obtain ⟨R,S,ht,rl,hs,sk,v⟩ := r.third q p u
  obtain ⟨m,cuts⟩ := bar.fix hs sk
  apply r.liftColor (k := 19280) (q := m) ha ma cov (by decide)
  intro T hT
  obtain ⟨B,gb,n,b⟩ := cuts _ (ha.tube R ma) (cov.grow ht.fin rl) _ (ht.sandwich hT)
  obtain ⟨C,w,ok⟩ := tile ha ((ha.tube R ma).inter gb.meas) hs b
  obtain ⟨Z,gz,see⟩ := Window.pull ha ht gb
  have vis : tube R (A ∩ Z) ⊆ tube R A ∩ B := by
    rintro y ⟨x,hx,e⟩
    exact ⟨⟨x,hx.1,e⟩,see _ hx.2 _ e⟩
  obtain ⟨d⟩ := r.board ha (cov.sub inter_subset_left) ord ht.fin v
    (by rw [w]; exact sub_pow sk _) ok vis
  exact ⟨Z,gz,d.residual ha (ma.inter gz.meas) r.test
    (Tile.restrict kp inter_subset_left) (Tile.restrict ku inter_subset_left)
    pos endCost room⟩

theorem middleRemoval (ha : BorelAction G X) (ma : MeasurableSet A) (cov : Covered c A)
    (bar : Barrier c) (ord : ¬IsOfFinOrder (c.δ t)) (p : P.width ⊆ (K : Set G))
    (kp : P.Keeps (returns D (radiusFor (alphabetSize D))) A) :
    Colorable (Arc D 1) A 77120 := by
  let j := radiusFor (finalCount D P.size)
  have h := returnTest r.test j
  obtain ⟨q,cuts⟩ := bar.fix h (r.zero j)
  apply r.liftColor (k := 38560) (q := q) ha ma cov (by decide)
  intro T hT
  obtain ⟨Z,gz,n,b⟩ := cuts _ ma cov T hT
  obtain ⟨U,w,ku⟩ := tile ha (ma.inter gz.meas) h b
  exact ⟨Z,gz,r.lastRemoval ha (ma.inter gz.meas) (cov.sub inter_subset_left) bar ord
    p (by rw [w]; exact sub_pow (r.zero j) n) (Tile.restrict kp inter_subset_left) ku⟩

/-- One numerical bound for all finite horizontal tests and all
effective nonidentity projections, including torsion. -/
theorem palette (ha : BorelAction G X) (ma : MeasurableSet A) (cov : Covered c A)
    (bar : Barrier c) : Colorable (Arc D 1) A 154240 := by
  by_cases ord : IsOfFinOrder (c.δ t)
  · exact enlargeColor (r.finiteColor ha ma cov bar ord) (by decide)
  let i := radiusFor (alphabetSize D)
  have h := returnTest r.test i
  obtain ⟨q,cuts⟩ := bar.fix h (r.zero i)
  apply r.liftColor (k := 77120) (q := q) ha ma cov (by decide)
  intro T hT
  obtain ⟨Z,gz,n,b⟩ := cuts _ ma cov T hT
  obtain ⟨P,w,kp⟩ := tile ha (ma.inter gz.meas) h b
  exact ⟨Z,gz,r.middleRemoval ha (ma.inter gz.meas) (cov.sub inter_subset_left) bar ord
    (by rw [w]; exact sub_pow (r.zero i) n) kp⟩

end Request
end Weiss.Ordered
