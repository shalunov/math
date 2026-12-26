import IUAllRelations
import IU1071Corrected

/-!
# Iterating the finite decoder inside the extension

A state is a subset of the rectangle of pairs of records. For each letter
the child test is a bounded relation on states and pairs. Taking the vote
gives the graph of a total update on the internal power set of the rectangle.
-/

set_option autoImplicit false

noncomputable section
namespace IU1081

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet IU1082 IU1082.Conventional
open StreamOps
open InvariantsUniversality.JPCube (Cantor)
open scoped Classical

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infix:20 " ⟺ₘ " => equiv

private def childTest (S : Z) (R : Z → Z → Prop) (X z : Z) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ r ∈ S, ∃ s ∈ S, z = pair x y ∧
    pair x r ∈ pairSep R S S ∧ pair y s ∈ pairSep R S S ∧ pair r s ∈ X

private theorem childTest_inside {E S W : Z} (B : BoundedOps E) (hS : S ∈ E)
    (hW : W ∈ E) {R : Z → Z → Prop} (hR : Inside E S S R) :
    Inside E W (prod S S) (childTest S R) := by
  unfold Inside at hR
  exact rel B hW (B.prod hS hS) [S,pairSep R S S] (by simp [hS,hR])
    ((Eb (arg 5) fun x => Eb (arg 5) fun y => Eb (arg 5) fun r => Eb (arg 5) fun s =>
      arg 0 ≐ₘ pack x y ∧ₘ pack x r ∊ₘ arg 6 ∧ₘ pack y s ∊ₘ arg 6 ∧ₘ pack r s ∊ₘ arg 1) 0)
    (by decide) (childTest S R) (fun _ _ _ => Iff.rfl)

private theorem childTest_iff {S X x y : Z} (hx : x ∈ S) (hy : y ∈ S) (R : Z → Z → Prop) :
    childTest S R X (pair x y) ↔
      ∃ r ∈ S, ∃ s ∈ S, R x r ∧ R y s ∧ pair r s ∈ X := by
  constructor
  · rintro ⟨a,ha,b,hb,r,hr,s,hs,he,h₁,h₂,h₃⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    exact ⟨r,hr,s,hs,(mem_rel hx hr).mp h₁,(mem_rel hy hs).mp h₂,h₃⟩
  · rintro ⟨r,hr,s,hs,h₁,h₂,h₃⟩
    exact ⟨x,hx,y,hy,r,hr,s,hs,rfl,(mem_rel hx hr).mpr h₁,(mem_rel hy hs).mpr h₂,h₃⟩

/-- The internal sections of a single relation give a functional, total
transition on the model's own subsets of the state domain. -/
private theorem iterate_sections {E W D A : Z} (B : BoundedOps E) (hW : W ∈ E) (hD : D ∈ E)
    (hp : ∀ X ∈ E, X ∈ W ↔ X ⊆ D) (hA : A ∈ W)
    {vote : Z → Z → Prop} (hv : Inside E W D vote) :
    ∃ u : ℕ → Z, graph u ∈ E ∧ u 0 = A ∧
      ∀ m, ∀ z ∈ D, z ∈ u (m+1) ↔ vote (u m) z := by
  let U := pairSep vote W D
  have hU : U ∈ E := hv
  let F (X : Z) := ZFSet.sep (fun z => pair X z ∈ U) D
  have mem (X : Z) (hx : X ∈ W) : F X ∈ W := by
    have hx' := B.transitive.mem_trans hx hW
    have h := B.transfer (.mem (.pair (.var 1) (.var 0)) (.var 2)) (by decide)
      [X,U] (by simp [hx',hU]) hD (fun z => pair X z ∈ U) (fun _ _ => Iff.rfl)
    exact (hp _ h).mpr fun _ hz => (mem_sep.mp hz).1
  let step := fun X Y : Z => ∀ z ∈ D, z ∈ Y ↔ pair X z ∈ U
  let L := pairSep step W W
  have hL : L ∈ E := rel B hW hW [D,U] (by simp [hD,hU])
    ((Ab (arg 5) fun z => z ∊ₘ arg 0 ⟺ₘ pack (arg 1) z ∊ₘ arg 6) 0)
    (by decide) step (fun _ _ _ => Iff.rfl)
  have edge (X Y : Z) : pair X Y ∈ L ↔ X ∈ W ∧ Y = F X := by
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,he,hxy⟩ := mem_pairSep.mp h
      obtain ⟨rfl,rfl⟩ := pair_inj.mp he
      have sub := (hp _ (B.transitive.mem_trans hy hW)).mp hy
      refine ⟨hx,ZFSet.ext fun z => ?_⟩
      rw [mem_sep]
      exact ⟨fun hz => ⟨sub hz,(hxy z (sub hz)).mp hz⟩,fun hz => (hxy z hz.1).mpr hz.2⟩
    · rintro ⟨hx,rfl⟩
      apply (mem_rel hx (mem X hx)).mpr
      intro z hz
      rw [mem_sep,and_iff_right hz]
  have single (X Y Z' : Z) (hY : pair X Y ∈ L) (hZ : pair X Z' ∈ L) : Y = Z' :=
    ((edge _ _).mp hY).2.trans ((edge _ _).mp hZ).2.symm
  have closed (X Y : Z) (h : pair X Y ∈ L) : ∃ Z', pair Y Z' ∈ L := by
    obtain ⟨hx,rfl⟩ := (edge _ _).mp h
    exact ⟨_,(edge _ _).mpr ⟨mem X hx,rfl⟩⟩
  obtain ⟨u,hu,h₀,hs⟩ := recursion_of_bounded B L hL single closed A (F A)
    ((edge _ _).mpr ⟨hA,rfl⟩)
  refine ⟨u,hu,h₀,?_⟩
  intro m z hz
  obtain ⟨hm,he⟩ := (edge _ _).mp (hs m)
  rw [he,mem_sep,and_iff_right hz]
  exact mem_rel hm hz

theorem iterate {E S : Z} (B : BoundedOps E) (hS : S ∈ E)
    (R : Fin 64 → Z → Z → Prop) (hR : ∀ t, Inside E S S (R t))
    (start : Z → Z → Prop) (hstart : Inside E S S start) :
    ∃ u : ℕ → Z, graph u ∈ E ∧
      (∀ x ∈ S, ∀ y ∈ S, pair x y ∈ u 0 ↔ start x y) ∧
      ∀ m, ∀ x ∈ S, ∀ y ∈ S, pair x y ∈ u (m+1) ↔
        IU1071Corrected.borelVote (fun t =>
          decide (∃ r ∈ S, ∃ s ∈ S, R t x r ∧ R t y s ∧ pair r s ∈ u m)) = true := by
  have hD := B.prod hS hS
  obtain ⟨W,hW,hp⟩ := B.power _ hD
  have hA : pairSep start S S ∈ W := by
    apply (hp _ hstart).mpr
    intro z hz
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp hz
    exact pair_mem_prod.mpr ⟨hx,hy⟩
  have h := Inside.boolean B hW hD IU1071Corrected.borelVote
    (fun t => childTest_inside B hS hW (hR t))
  obtain ⟨u,hu,h₀,hs⟩ := iterate_sections B hW hD hp hA h
  refine ⟨u,hu,?_,?_⟩
  · intro x hx y hy
    rw [h₀]
    exact mem_rel hx hy
  · intro m x hx y hy
    rw [hs m _ (pair_mem_prod.mpr ⟨hx,hy⟩)]
    apply iff_of_eq
    apply congrArg (fun v => IU1071Corrected.borelVote v = true)
    exact funext fun t => Bool.eq_iff_iff.mpr
      (decide_eq_true_iff.trans ((childTest_iff (X := u m) hx hy (R t)).trans decide_eq_true_iff.symm))

/-- Read the section of the iteration graph at the two fixed records. -/
theorem read_graph {E : Z} (B : BoundedOps E) (u : ℕ → Z) (hu : graph u ∈ E)
    {x y : Z} (hx : x ∈ E) (hy : y ∈ E) (b : Cantor)
    (he : ∀ m, pair x y ∈ u m ↔ b m = true) : real b ∈ E := by
  let D := sUnion (sUnion (graph u))
  have hD : D ∈ E := B.sUnion (B.sUnion hu)
  have bound (m : ℕ) : u m ∈ D := by
    have hm := (mem_graph u m (u m)).mpr rfl
    exact mem_sUnion.mpr ⟨{nat m,u m},mem_sUnion.mpr ⟨_,hm,mem_pair.mpr (.inr rfl)⟩,
      mem_pair.mpr (.inr rfl)⟩
  let Q := fun i => ∃ X ∈ D, pair i X ∈ graph u ∧ pair x y ∈ X
  have h := B.transfer
    ((Eb (arg 1) fun X => pack (arg 0) X ∊ₘ arg 2 ∧ₘ pack (arg 3) (arg 4) ∊ₘ X) 0)
    (by decide) [D,graph u,x,y] (by simp [hD,hu,hx,hy]) B.infinity Q (fun _ _ => Iff.rfl)
  have bit (m : ℕ) : Q (nat m) ↔ b m = true := by
    rw [← he m]
    constructor
    · rintro ⟨X,_,hg,hxy⟩
      rwa [(mem_graph u m X).mp hg]
    · exact fun hxy => ⟨_,bound m,(mem_graph u m _).mpr rfl,hxy⟩
  suffices ZFSet.sep Q ZFSet.omega = real b by rwa [← this]
  refine ZFSet.ext fun i => ?_
  rw [mem_sep]
  constructor
  · rintro ⟨hi,hq⟩
    obtain ⟨m,rfl⟩ := Pool.omega_cases hi
    exact (mem_real b m).mpr ((bit m).mp hq)
  · intro hi
    have hw := real_sub _ hi
    obtain ⟨m,rfl⟩ := Pool.omega_cases hw
    exact ⟨hw,(bit m).mpr ((mem_real b m).mp hi)⟩

end IU1081
