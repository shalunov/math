import GroundUnion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c t Z p x : ZFSet.{u}} {P : InternalForcing M} (B : Ground M l)

def Descent (P : InternalForcing M) (Z : ZFSet.{u}) :=
  IsFunc omega P.carrier Z ∧ ∀ n ∈ omega, ∀ p q,
    pair n p ∈ Z → pair (insert n n) q ∈ Z → pair q p ∈ P.orderCode

def PrepRows (M t Z : ZFSet.{u}) :=
  relation omega t (fun n x => ∃ p ∈ M, ∃ y ∈ M, pair n p ∈ Z ∧ pair x y ∈ p)

def PrepDomain (M t Z : ZFSet.{u}) :=
  ZFSet.sep (fun x => ∃ n ∈ M, pair n x ∈ PrepRows M t Z) t

include B in
theorem Ground.low (v : Levels M l a b c t) {i} (hi : i ∈ a) : Below M i omega :=
  B.short v.first.2.1 B.nat v.first.1 hi

include B in
theorem Ground.topRank (v : Levels M l a b c t) : Ranked M t ∧ omega ⊆ t := by
  have k := v.high.2.1
  have w := infinite_up (i := l) (M := M)
    ⟨B.initial,fun f => B.natInfinite.2 (finite_down f B.large)⟩ k
  exact ⟨⟨v.high.1,t,v.high.1,w,B.below_sub v.high.1 v.high.1 (fun _ e => e)⟩,
    fun _ h => k.2.1.1.1 _ k.1 _ (B.initial.1.1 _ B.large _ h)⟩

include B in
theorem Ground.topGrid (v : Levels M l a b c t) : Ranked M (prod t omega) :=
  Ranked.product B (B.topRank v).1 v.high.1 B.nat (fun _ h => h) (B.topRank v).2

include B in
theorem Ground.prep_rank (v : Levels M l a b c t) (h : IsCohen M t a P) :
    Ranked M P.carrier := by
  have d : digits.{u} ⊆ t := by
    intro x hx
    apply (B.topRank v).2
    rcases mem_pair.mp hx with rfl|rfl
    · exact omega_zero
    exact number_mem 1
  apply B.rank_subsets (Ranked.product B (B.topRank v).1 v.high.1 B.bits (fun _ x => x) d)
    P.carrier_mem
  intro p hp z hz
  obtain ⟨_,D,_,s,_,f⟩ := (h.cond _).mp hp
  obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp (f.1 hz)
  exact pair_mem_prod.mpr ⟨s a,b⟩

include B in
theorem Ground.prep_domain (v : Levels M l a b c t) (h : IsCohen M t a P)
    (hz : Z ∈ M) (f : IsFunc omega P.carrier Z) :
    PrepDomain M t Z ∈ M ∧ Small M a (PrepDomain M t Z) := by
  have hw := B.nat
  have r : PrepRows M t Z ∈ M := B.rel hw v.high.1 (by internal_def)
  have d : PrepDomain M t Z ∈ M := B.sep v.high.1 (by internal_def)
  refine ⟨d,omega,v.first.2.1.1,B.countable_union v.high.1 hw r (B.topGrid v)
    (B.below_sub hw hw (fun _ x => x)) ?_ d (fun _ k => (mem_sep.mp k).1) ?_⟩
  · intro n hn
    obtain ⟨p,hp,_⟩ := f.2 _ hn
    obtain ⟨_,D,hd,s,⟨i,hi,Y,hY,e⟩,j⟩ := (h.cond p).mp (pair_mem_prod.mp (f.1 hp)).2
    refine ⟨D,hd,s,B.compose hd hw ⟨Y,hY,e⟩ (B.low v hi),?_⟩
    intro x _ k
    obtain ⟨_,_,p',_,_,_,hp',m⟩ := rel_mem.mp k
    rw [func_single f hp' hp] at m
    exact (pair_mem_prod.mp (j.1 m)).1
  intro x hx
  obtain ⟨_,n,_,q⟩ := mem_sep.mp hx
  exact ⟨n,(rel_mem.mp q).1,q⟩

end IU1634.Internal
