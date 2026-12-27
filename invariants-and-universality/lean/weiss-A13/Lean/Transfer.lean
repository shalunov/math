module

public import Horizontal
public import Mathlib.GroupTheory.Solvable

/-!
Transfer from finite rules on every normalizer quotient. This module
uses the horizontal and two-scale results of the pinned upstream source.
It does not call the upstream nilpotent-quotient conclusion.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

variable {G X P : Type*} [Group G] [Group P] [MulAction G X]
  {K : Subgroup G} {Y Z : Set X} {U : Set P} {S T L : Set G}
  {q k : ℕ}

abbrev Tags (P : Type*) := fun (_ : P) => Fin 16

/-- Exactly the finite rule needed on a displacement group. -/
def HasRules (P : Type*) [Group P] : Prop :=
  ∃ k : ℕ, ∀ U : Set P, Test U → Nonempty (Rule U (Tags P) k)

variable [MeasurableSpace X]

theorem readFibers (R : Rule U (Tags P) k) {a : X → P → X} {b : P → X → Fin 16}
    (ma : ∀ r, Measurable fun x => a x r) (mb : ∀ h, Fibers (b h)) :
    Fibers (fun x => R.read (observe a b x)) := by
  let : Finite R.I := R.tags.to_subtype
  let : Finite R.F := R.readFin.to_subtype
  let code (x : X) (i : R.I) (r : R.F) := b i.val (a x r.val)
  have mc : Fibers code := by
    intro z
    refine (borel_all fun i : R.I => borel_all fun r : R.F =>
      (mb i.val |>.comp (ma r.val)) (z i r)).congr ?_
    exact fun x => ⟨fun e => funext fun i => funext fun r => e i r,
      fun e i r => congrFun (congrFun e i) r⟩
  have key (x y : X) (e : code x = code y) :
      R.read (observe a b x) = R.read (observe a b y) :=
    R.same _ _ fun i hi r hr => congrFun (congrFun e ⟨i,hi⟩) ⟨r,hr⟩
  intro j
  refine (borel_ex fun z : R.I → R.F → Fin 16 =>
    (mc z).and (borel_const (∃ y : X, code y = z ∧ R.read (observe a b y) = j))).congr ?_
  intro x
  constructor
  · rintro ⟨z,hz,y,e,hj⟩
    exact (key _ _ (hz.trans e.symm)).trans hj
  exact fun e => ⟨_,rfl,x,rfl,e⟩

variable [Countable G] [StandardBorelSpace X]

theorem cover (ha : BorelAction G X) (hs : Test S) (my : MeasurableSet Y)
    (gz : Good T q Z) {f : X → Fin k} (mf : Fibers f) (hl : Test L)
    (vis : ∀ j, Visible L (Reach S {x | x ∈ Y ∩ Z ∧ f x = j})) :
    TwoCover (Fin k) Y S T L q := by
  obtain ⟨W,d,cut,inc⟩ := gz.cuts
  refine ⟨fun j => Reach S {x | x ∈ Y ∩ Z ∧ f x = j},?_,W,d,cut,?_⟩
  · intro j
    have m : MeasurableSet {x | x ∈ Y ∩ Z ∧ f x = j} :=
      (my.inter gz.meas).inter (mf j)
    exact ⟨⟨fun e => e.symm hs,Reach.trans,ha.reach S m,
      Visible.fin (vis j) hl.fin,Reach.orbit⟩,vis j,reach_separated⟩
  intro x hx
  by_cases hit : ∃ i, x ∈ W i
  · exact .inr hit
  have hz := inc (remaining_iff.mpr ⟨mem_univ x,not_exists.mp hit⟩)
  exact .inl ⟨f x,Reach.refl ⟨⟨hx,hz⟩,rfl⟩⟩

variable [K.Normal] [Group.IsNilpotent K]

theorem solve (c : Chart K Y P) (ha : BorelAction G X)
    (my : MeasurableSet Y) (rules : HasRules P) :
    ∃ k : ℕ, H (kernelCaps K) (Fin k) Y := by
  obtain ⟨k,rule⟩ := rules
  refine ⟨k,?_⟩
  intro A ba
  have bound : BoundedBy K A := ba
  have hu := toTest (c.control bound.1).1
  obtain ⟨R⟩ := rule _ hu
  have hv := R.finite hu
  let D := c.rep '' R.V
  have fd : D.Finite := hv.image _
  obtain ⟨F,q,hf,fk,first⟩ := readings c ha hv bound
  obtain ⟨m,second⟩ := tags c ha hv hf fk R.tags R.nonid
  have bh := BoundedBy.closure hf fk
  have bd : BoundedBy K D := .of_fin fd
  refine ⟨_,q+m,(bd.inv.mul (bh.mul bh)).close,?_⟩
  intro S hs sa T ht
  obtain ⟨Z,gz,L,hl,lf,a,ma,step,sync⟩ := first S hs sa T ht
  obtain ⟨W,gw,b,mb,sep⟩ := second L hl lf T ht
  have hlab := toTest (fd.inv.mul (hl.fin.mul hl.fin))
  have inc : closeTest (D⁻¹ * (L*L)) ⊆
      closeTest (D⁻¹ * ((Subgroup.closure F : Set G)*(Subgroup.closure F : Set G))) :=
    fun _ h => by
      have u := mul_subset_mul (Subset.refl (D⁻¹)) (mul_subset_mul lf lf)
      rcases h with e|e|e
      · exact .inl e
      · exact .inr (.inl (u e))
      · exact .inr (.inr (mem_inv.mpr (u (mem_inv.mp e))))
  refine ⟨_,hlab,inc,cover ha hs my (gz.inter gw) (readFibers R ma mb) hlab ?_⟩
  intro j x y path
  have hx := path.left.1
  have hy := path.right.1
  have proper (x : X) (hx : x ∈ Y ∩ (Z ∩ W)) :
      Legal R.I R.V (observe a b x) := by
    intro h hh r hr hr'
    exact sep x ⟨hx.1,hx.2.2⟩ h hh r hr hr' _ _
      (step x hx.2.1 r hr) (step x hx.2.1 _ hr')
  obtain ⟨p,hp,eq⟩ := R.follow (a := a) hu (fun x hx y hy e => by
    obtain ⟨u,hu',s⟩ := sync x ⟨hx.1,hx.2.1⟩ y ⟨hy.1,hy.2.1⟩ e
    exact ⟨u,subset_close hu',s⟩) proper path
  have vp : p⁻¹ ∈ R.V := by
    simpa using R.guard_mem (mul_mem_mul R.start (R.pad hu R.base)) (R.pad hu hp)
  have orig := step x hx.2.1 _ (R.one hu)
  rw [c.r1,one_smul] at orig
  have last := step y hy.2.1 _ vp
  rw [eq] at last
  have e : Step D y (c.rep p⁻¹ • y) := ⟨_,mem_image_of_mem _ vp,rfl⟩
  exact (e.flip.comp ((last.symm hl).comp orig)).mono subset_close

end Weiss.Window
end
end

@[expose] public section
noncomputable section
namespace Weiss.Window
open Classical Set
open scoped Pointwise

variable {G X P : Type*} [Group G] [Group P] [MulAction G X]
  {K : Subgroup G}


/-- The maximum condition for subgroups. For solvable groups this is
equivalent to polycyclicity. -/
def MaxGroups (P : Type*) [Group P] := ∀ H : Subgroup P, H.FG

theorem maxSubgroup (m : MaxGroups P) (N : Subgroup P) : MaxGroups N :=
  fun H => fg_pull (m (H.map N.subtype))

theorem maxQuotient (m : MaxGroups P) (N : Subgroup P) [N.Normal] :
    MaxGroups (P ⧸ N) := by
  intro H
  let f := QuotientGroup.mk' N
  have h := fg_image f (m (H.comap f))
  have e : (H.comap f).map f = H := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    intro ha
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
    exact ⟨x,ha,rfl⟩
  rwa [e] at h

/-
The next two proofs adapt pin_cover and with_pin_chart from Stanislav
Shalunov, BorelProof/Stabilizers.lean, shalunov/math @ 8bfe4727,
Apache-2.0. The nilpotent finite-generation argument is replaced by
the maximum condition, with solvability passed to normalizer quotients.
-/
open Subgroup

theorem coveredByPins (noeth : MaxGroups P) (π : G →* P) (x : X) :
    ∃ R : Finset G, Pin π R x := by
  let U := MulAction.stabilizer G x
  obtain ⟨A,hA,fa⟩ := (Subgroup.fg_iff _).mp (noeth (U.map π))
  have sa : A ⊆ π '' (U : Set G) :=
    fun _ h => (show closure A ≤ U.map π from hA.le) (subset_closure h)
  obtain ⟨B,sb,fb,eb⟩ := fa.exists_subset_finite_image_eq sa
  refine ⟨fb.toFinset, ?_⟩
  unfold Pin
  rw [fb.coe_toFinset,eb,hA]
  exact ⟨fun _ h => (closure_le U).mpr sb h, fun g h => ⟨g,h,rfl⟩⟩


universe v
theorem pinChart {P' : Type v} [Group P'] [Group.IsSolvable P'] (noeth : MaxGroups P')
    [Countable P'] {π' : G →* P'} (surj : Function.Surjective π') (ker : K = π'.ker)
    (R : Finset G) {Z : Prop}
    (all : ∀ (Q : Type v) [Group Q] [Group.IsSolvable Q] [Countable Q],
      MaxGroups Q →
      Chart K {x : X | Pin π' R x} Q → Z) : Z := by
  let J := Subgroup.closure (π' '' (R : Set G))
  let N := normalizer (J : Set P')
  let W := J.subgroupOf N
  have le : J ≤ N := le_normalizer
  have : W.Normal := (normal_subgroupOf_iff_le_normalizer le).mpr le_rfl
  let Q := N ⧸ W
  have : Countable Q := (QuotientGroup.mk_surjective : Function.Surjective
      (QuotientGroup.mk : N → Q)).countable
  let L := N.comap π'
  let δ (g : G) : Q := if h : π' g ∈ N then QuotientGroup.mk (⟨π' g,h⟩ : N) else 1
  have d1 : ∀ g ∈ L, δ g = 1 ↔ π' g ∈ J := by
    intro g hg
    have m : π' g ∈ N := hg
    simp only [δ,dite_eq_left m]
    exact QuotientGroup.eq_one_iff (N := W) (⟨π' g,m⟩ : N)
  have sur : ∀ q : Q, ∃ g ∈ L, δ g = q := by
    intro q
    obtain ⟨u,rfl⟩ := (QuotientGroup.mk_surjective : Function.Surjective
      (QuotientGroup.mk : N → Q)) q
    obtain ⟨g,e⟩ := surj (u : P')
    have m : π' g ∈ N := e.symm ▸ u.property
    refine ⟨g,m,?_⟩
    simp only [δ,dite_eq_left m]
    exact congrArg (QuotientGroup.mk : N → Q) (Subtype.ext e)
  choose rep repL repQ using sur
  have h1 := (d1 1 L.one_mem).mpr (by rw [map_one]; exact J.one_mem)
  apply all Q (maxQuotient (maxSubgroup noeth N) W)
  refine ⟨L,δ,h1,?_,?_,fun x hx g hy => pin_stay g hx hy,?_,?_,
    fun q => if q = 1 then 1 else rep q,ite_eq_left rfl,?_⟩
  · intro a ha b hb
    have ma : π' a ∈ N := ha
    have mb : π' b ∈ N := hb
    have m : π' (a*b) ∈ N := L.mul_mem ha hb
    simp only [δ,dite_eq_left ma,dite_eq_left mb,dite_eq_left m]
    exact congrArg (QuotientGroup.mk : N → Q)
      (show (⟨π' (a*b),m⟩ : N) = ⟨π' a,ma⟩ * ⟨π' b,mb⟩ from Subtype.ext (map_mul π' _ _))
  · intro k hk
    have m : π' k ∈ J := by rw [show π' k = 1 from (show k ∈ π'.ker by rwa [← ker])]; exact J.one_mem
    exact ⟨le m,(d1 k (le m)).mpr m⟩
  · intro x hx g hg
    have m := hx.2 g hg
    exact (d1 _ (le m)).mpr m
  · intro g hg eg
    obtain ⟨b,e,fix⟩ := pin_lift (X := X) ((d1 g hg).mp eg)
    refine ⟨g*b⁻¹,?_,?_⟩
    · rw [ker]
      change π' (g*b⁻¹) = 1
      rw [map_mul,map_inv,e,mul_inv_cancel]
    intro x hx
    rw [mul_smul,inv_smul_eq_iff.mpr (fix x hx).symm]
  · intro q
    by_cases eq : q = 1
    · rw [ite_eq_left eq,eq]; exact ⟨L.one_mem,h1⟩
    rw [ite_eq_right eq]
    exact ⟨repL q,repQ q⟩


variable [MeasurableSpace X] [Countable G] [StandardBorelSpace X]
  [K.Normal] [Group.IsNilpotent K]

/-- All-action transfer with precisely the finite geometric input left
as an explicit hypothesis. This statement does not require a free action. -/
theorem transfer {P' : Type v} [Group P'] [Group.IsSolvable P'] [Countable P']
    (noeth : MaxGroups P') (ha : BorelAction G X) (π : G →* P')
    (surj : Function.Surjective π) (ker : K = π.ker)
    (geometry : ∀ (Q : Type v) [Group Q] [Group.IsSolvable Q] [Countable Q],
      MaxGroups Q → HasRules Q) :
    Hyperfinite (MulAction.orbitRel G X).r := by
  obtain ⟨R,r⟩ := exists_surjective_nat (Finset G)
  let D (n : ℕ) := {x : X | Pin π (R n) x}
  have m (i : ℕ) : MeasurableSet (D i) := pin_measurable ha π _
  refine hyperfinite_of_domain_covers ha D m ?_ ?_
  · intro x
    obtain ⟨A,u⟩ := coveredByPins noeth π x
    obtain ⟨i,rfl⟩ := r A
    exact ⟨i,u⟩
  intro i
  refine pinChart (X := X) noeth surj ker (R i) ?_
  intro Q _ _ _ fg c
  exact ⟨kernelCaps K,solve c ha (m i) (geometry Q fg)⟩

end Weiss.Window
end
end
