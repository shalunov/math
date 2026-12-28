import AdvanceGrid1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

def ThroughGrid (T U : GPanel C) (K d e r : ZFSet.{u}) :=
  (∀ x ∈ M, x ∈ d → x = K ∨ x ∈ K) ∧
    ∀ z ∈ M, z ∈ T.d ∪ U.d → (z = K ∨ z ∈ K) →
      Met M (GridOf T U) (T.e ∪ U.e) (GPool T U) z d e r

def EligibleAt (T U : GPanel C) (p K w : ZFSet.{u}) :=
  ∃ q ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ r ∈ M,
    PartsG M w q d e r ∧ pair q p ∈ P.locked.orderCode ∧ ThroughGrid T U K d e r

def WalkDomain (T U : GPanel C) (p : ZFSet.{u}) :=
  relation (T.d ∪ U.d) C.graph.carrier (EligibleAt T U p)

def Stride (C : Comparison P O H) (x y : ZFSet.{u}) :=
  x = y ∨ ∃ K ∈ M, ∃ f ∈ M, ∃ j ∈ M, ∃ g ∈ M,
    x = pair K f ∧ y = pair j g ∧ j ∈ K ∧ pair f g ∈ C.graph.orderCode

def WalkOrder (T U : GPanel C) (p : ZFSet.{u}) :=
  relation (WalkDomain T U p) (WalkDomain T U p) (Stride C)

theorem Stride.read (h : Stride C (pair x f) (pair y g)) :
    (x = y ∧ f = g) ∨ (y ∈ x ∧ pair f g ∈ C.graph.orderCode) := by
  rcases h with e|⟨_,_,_,_,_,_,_,_,a,k,m,l⟩
  · exact .inl (pair_inj.mp e)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp a
  obtain ⟨rfl,rfl⟩ := pair_inj.mp k
  exact .inr ⟨m,l⟩

theorem walk_sub : WalkDomain T U p ⊆ prod (T.d ∪ U.d) C.graph.carrier := by
  intro y i
  unfold WalkDomain relation at i
  exact (mem_sep.mp i).1

include B v in
set_option maxHeartbeats 4800000 in
theorem walk_codes (T U : GPanel C) (pm : p ∈ M) :
    Ranked M (WalkDomain T U p) ∧ WalkOrder T U p ∈ M := by
  have w := (T.size B v).sum B (U.size B v) B.omega_square
  have y := stage_size B v C
  have m := w.1
  have g := grid_in B T U
  have e := B.space.union T.view.edges U.view.edges
  have n := (pool_support B v T U).1
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  have h := P.locked.order_mem
  have d : WalkDomain T U p ∈ M := B.rel m y.1 (by
    unfold EligibleAt ThroughGrid PartsG Met Lands
    internal_def)
  have u := C.graph.order_mem
  exact ⟨Ranked.subset B (Ranked.mul B (B.omega_square.rank w.1 w.2)
    (((v.steps B).2.2.square B).rank y.1 y.2)) d walk_sub,
    B.rel d d (by unfold Stride; internal_def)⟩

include B v in
theorem grid_walk (T U : GPanel C) (pm : p ∈ M) :
    ∃ D, AtMost M omega D ∧ D ⊆ WalkDomain T U p ∧ LinearOn (WalkOrder T U p) D ∧
      ∀ x ∈ WalkDomain T U p, (∀ y ∈ D, pair x y ∈ WalkOrder T U p) → x ∈ D := by
  obtain ⟨r,m⟩ := walk_codes B v T U pm
  apply maximal_chain B (v.steps B).1 r m (fun _ i => rel_mem.mpr ⟨i,i,.inl rfl⟩)
  intro A am sub lin
  have w := (T.size B v).sum B (U.size B v) B.omega_square
  let X := relation (T.d ∪ U.d) A (fun i y => ∃ t ∈ M, y = pair i t)
  have xm : X ∈ M := B.rel w.1 am (by internal_def)
  apply B.image_bound B.omega_square w.1 am xm w.2
  · intro i x y l k
    obtain ⟨_,a,_,_,rfl⟩ := rel_mem.mp l
    obtain ⟨_,b,_,_,rfl⟩ := rel_mem.mp k
    rcases lin _ a _ b with c|c
    · rcases Stride.read (C := C) (rel_mem.mp c).2.2 with ⟨_,rfl⟩|⟨n,_⟩
      · rfl
      exact (mem_irrefl _ n).elim
    rcases Stride.read (C := C) (rel_mem.mp c).2.2 with ⟨_,rfl⟩|⟨n,_⟩
    · rfl
    exact (mem_irrefl _ n).elim
  intro x i
  obtain ⟨y,h,t,z,rfl⟩ := mem_prod.mp (walk_sub (sub i))
  exact ⟨_,h,rel_mem.mpr ⟨h,i,_,B.transitive C.graph.carrier_mem z,rfl⟩⟩
end IU1634.Internal
