module

public import Control

/-!
The effective projection of t decides whether the cyclic list is finite.
The actual quotient by K is used separately for every formal word,
including those with intermediate points outside the request domain.
-/

@[expose] public section
noncomputable section
namespace Weiss.Ordered

open Classical Set Multiplicative
open scoped Pointwise

variable {G Q X : Type*} [Group G] [Group Q] [MulAction G X]
  {K : Subgroup G} [K.Normal] {Y A B : Set X} {c : Chart K Y Q} {S R : Set G}
  {x y : X} {g h t : G} {D : Alphabet G} {n k : ℕ} {i j : ℤ}

def heightHom (K : Subgroup G) [K.Normal] (t : G) :
    G × Multiplicative ℤ →* G ⧸ K where
  toFun w := (QuotientGroup.mk' K t) ^ w.2.toAdd
  map_one' := zpow_zero _
  map_mul' _ _ := zpow_add _ _ _

def aligned (K : Subgroup G) [K.Normal] (t : G) : Subgroup (G × Multiplicative ℤ) :=
  ((QuotientGroup.mk' K).comp (MonoidHom.fst _ _)).eqLocus (heightHom K t)

structure Request (c : Chart K Y Q) (t : G) (D : Alphabet G) : Prop where
  inside : t ∈ c.L
  nontrivial : c.δ t ≠ 1
  test : Test D
  tracks : D ⊆ (aligned K t : Set (G × Multiplicative ℤ))

def letters (t : G) (S : Set G) : Alphabet G :=
  closeTest ((fun a => (t*a,ofAdd (1:ℤ))) '' S)

theorem request (ht : t ∈ c.L) (np : c.δ t ≠ 1) (fs : S.Finite)
    (sk : S ⊆ (K : Set G)) : Request c t (letters t S) := by
  refine ⟨ht,np,toTest (fs.image _),close_sub ?_⟩
  rintro _ ⟨a,ha,rfl⟩
  change (QuotientGroup.mk' K) (t*a) = (QuotientGroup.mk' K t) ^ (1:ℤ)
  have e : QuotientGroup.mk' K a = 1 := (QuotientGroup.eq_one_iff a).mpr (sk ha)
  rw [map_mul,e,mul_one,zpow_one]

theorem letter (t : G) (h : Step S x y) : Arc (letters t S) 1 x (t • y) := by
  obtain ⟨g,v,rfl⟩ := h
  exact ⟨t*g,by rw [Word,pow_one]; exact subset_close (mem_image_of_mem _ v),mul_smul _ _ _⟩

namespace Request

variable (r : Request c t D)
include r

theorem project (w : Word D n i g) :
    QuotientGroup.mk' K g = QuotientGroup.mk' K t ^ i :=
  sub_pow r.tracks n w

theorem zero (n : ℕ) : returns D n ⊆ (K : Set G) := by
  intro g w
  have e := r.project (show Word D n 0 g from w)
  rw [zpow_zero] at e
  exact (QuotientGroup.eq_one_iff g).mp e

theorem align (w : Word D n i g) (j : ℤ) : t^j*g*(t^(j+i))⁻¹ ∈ K := by
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' K _ = 1
  rw [map_mul,map_mul,map_inv,map_zpow,map_zpow,r.project w,zpow_add,mul_inv_cancel]

theorem transport (w : Word D n i g) : g ∈ c.L ∧ c.δ g = c.δ t ^ i := by
  have u := r.align w 0
  rw [zpow_zero,one_mul,zero_add] at u
  have e := c.ker _ u
  have h := c.L.zpow_mem r.inside i
  have m := c.L.mul_mem e.1 h
  rw [inv_mul_cancel_right] at m
  refine ⟨m,?_⟩
  have a := e.2
  rw [c.mul _ m _ (c.L.inv_mem h),c.inv h,deltaPow r.inside] at a
  exact mul_inv_eq_one.mp a

theorem cyclic (w : g ∈ moves D) : g ∈ c.L ∧ c.δ g ∈ Subgroup.zpowers (c.δ t) := by
  obtain ⟨⟨g,i⟩,u,rfl⟩ := w
  have a := r.transport (show Word D 1 i.toAdd g by rwa [Word,pow_one])
  exact ⟨a.1,i.toAdd,a.2.symm⟩

variable [MeasurableSpace X] [StandardBorelSpace X] [Countable G] [Countable Q]

theorem guards (ha : BorelAction G X) (ma : MeasurableSet A) (cov : Covered c A)
    (le : 3 ≤ k) : OnGuards G (Arc D 1) A k := by
  have o : OnGuards G (Arc D 1) A 3 := by
    apply localColor ha ma cov r.nontrivial
    rintro x y ⟨g,w,e⟩
    exact ⟨g,(r.transport w).1,by rw [(r.transport w).2,zpow_one],e⟩
  exact fun S R hs g => enlargeColor (o S R hs g) le

theorem liftColor (ha : BorelAction G X) (ma : MeasurableSet A) (cov : Covered c A)
    (le : 3 ≤ k) {q : ℕ}
    (h : ∀ T : Set G, Test T → After (Arc D 1) A T q k) :
    Colorable (Arc D 1) A (k+k) :=
  erase ha (moveTest r.test) ma (fun _ _ e => e.step) (r.guards ha ma cov le) h

end Request

variable [MeasurableSpace X] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
theorem Tile.across (P : Tile G X) (e : P.cut x = P.cut y) : Step (P.width^2) x y := by
  rw [sq]
  have v := P.near x
  rw [e] at v
  exact ((P.near y).symm P.test).comp v

theorem Tile.guard (P : Tile G X) : Guard (P.width^2) (fun x y => P.cut x = P.cut y) :=
  ⟨⟨Eq.symm,Eq.trans,borel_equal.pull (P.measurable.comp measurable_fst)
    (P.measurable.comp measurable_snd),
    fun x => (P.bound (P.cut x)).1.subset fun _ e => e.symm,
    fun e => (P.across e).orbit⟩,fun _ => rfl,fun e => P.across e⟩

variable [Countable G] [Countable Q]

theorem onSmall (ha : BorelAction G X) (ma : MeasurableSet A) (hs : Test S)
    (b : Small S A n) {E : X → X → Prop} (edge : ∀ x y, E x y → Step S x y)
    (o : OnGuards G E A k) : Colorable E A k := by
  obtain ⟨P,_,m⟩ := tile ha ma hs b
  obtain ⟨f,u,v⟩ := o _ _ (P.test.pow 2) P.guard
  exact ⟨_,u,fun x hx y hy e => v _ hx _ hy ⟨e,m _ hx _ hy (edge _ _ e)⟩⟩

namespace Request
variable (r : Request c t D)
include r

omit [Countable G] [Countable Q] [StandardBorelSpace X] [MeasurableSpace X] in
/-- Move horizontally at the currently tracked offset. This does not
require compatible choices of representative in the effective quotient. -/
theorem trackFinite (l : ∀ p ∈ Subgroup.zpowers (c.δ t), c.rep p ∈ R)
    (ht : Test R)
    (v : ∀ g ∈ R * moves D * R, g ∈ c.L → c.δ g = 1 → ∀ x ∈ tube R A, Step S x (g • x))
    (b : Small S (tube R A ∩ B) n)
    {Z : Set X} (link : ∀ x ∈ Z, ∀ y, Step R x y → y ∈ B) :
    Small (moves D) (A ∩ Z) (R.ncard*n) := by
  let H := Subgroup.zpowers (c.δ t)
  have lift (x : X) (hx : x ∈ A ∩ Z) (p : Q) (hp : p ∈ H) :
      c.rep p • x ∈ tube R A ∩ B :=
    ⟨⟨x,hx.1,_,l _ hp,rfl⟩,link _ hx.2 _ ⟨_,l _ hp,rfl⟩⟩
  intro x
  refine ((b x).tube ht.fin).sub ?_
  intro y hy
  have a : ∃ p ∈ H, Reach S (tube R A ∩ B) x (c.rep p • y) := by
    change Reach (moves D) (A ∩ Z) x y at hy
    induction hy with
    | refl hx =>
      have u := lift _ hx 1 H.one_mem
      rw [c.r1,one_smul] at u
      exact ⟨1,H.one_mem,by rw [c.r1,one_smul]; exact .refl u⟩
    | @tail y z h e hz ih =>
      obtain ⟨p,hp,a⟩ := ih
      obtain ⟨g,hg,rfl⟩ := e
      obtain ⟨gl,gm⟩ := r.cyclic hg
      let s := p * (c.δ g)⁻¹
      have hs : s ∈ H := H.mul_mem hp (H.inv_mem gm)
      refine ⟨s,hs,a.tail ?_ (lift _ hz s hs)⟩
      have u := (c.sect s).1
      have d := (c.sect p).1
      have one : c.δ (c.rep s * g * (c.rep p)⁻¹) = 1 := by
        rw [c.mul _ (c.L.mul_mem u gl) _ (c.L.inv_mem d),c.mul _ u _ gl,c.inv d,
          (c.sect p).2,(c.sect s).2,show s = p*(c.δ g)⁻¹ from rfl,inv_mul_cancel_right,
          mul_inv_cancel]
      have step := v _ (mul_mem_mul (mul_mem_mul (l _ hs) hg) (ht.inv (l _ hp)))
        (c.L.mul_mem (c.L.mul_mem u gl) (c.L.inv_mem d)) one _ a.right.1
      rwa [mul_smul,inv_smul_smul,mul_smul] at step
  obtain ⟨p,hp,h⟩ := a
  exact ⟨_,h,_,ht.inv (l p hp),inv_smul_smul _ _⟩

theorem finiteColor (ha : BorelAction G X) (ma : MeasurableSet A) (cov : Covered c A)
    (bar : Barrier c) (ord : IsOfFinOrder (c.δ t)) : Colorable (Arc D 1) A 6 := by
  let H := Subgroup.zpowers (c.δ t)
  have f : (H : Set Q).Finite := Set.finite_coe_iff.mp
    (Finite.of_equiv _ (finEquivZPowers ord))
  let R := closeTest (c.rep '' (H : Set Q))
  have ht : Test R := toTest (f.image _)
  have rl : R ⊆ (c.L : Set G) := close_sub (by rintro _ ⟨p,_,rfl⟩; exact (c.sect p).1)
  have l (p : Q) (hp : p ∈ H) : c.rep p ∈ R := subset_close (mem_image_of_mem _ hp)
  have ca := cov.grow ht.fin rl
  obtain ⟨S,hs,sk,w⟩ := ca.correct (ht.sandwich (moveTest r.test)).fin
  obtain ⟨q,cuts⟩ := bar.fix hs sk
  apply r.liftColor (k := 3) (q := q) ha ma cov (by decide)
  intro T hT
  obtain ⟨B,gb,n,b⟩ := cuts _ (ha.tube R ma) ca _ (ht.sandwich hT)
  obtain ⟨Z,gz,vis⟩ := Window.pull ha ht gb
  have a := ma.inter gz.meas
  exact ⟨Z,gz,onSmall ha a (moveTest r.test) (r.trackFinite l ht w b vis)
    (fun _ _ e => e.step) (r.guards ha a (cov.sub inter_subset_left) le_rfl)⟩

end Request
end Weiss.Ordered
