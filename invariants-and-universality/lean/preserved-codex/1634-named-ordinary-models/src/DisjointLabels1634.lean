import ColorPalette1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {b L R : ZFSet.{u}} (B : Ground M l)

structure Sides (b L R : ZFSet.{u}) : Prop where
  left : Injects (prod b omega) b L
  right : Injects b b R
  apart : ∀ x y z, pair x z ∈ L → pair y z ∈ R → False

include B in
theorem sides_exist (v : Square M b) : ∃ L ∈ M, ∃ R ∈ M, Sides b L R := by
  have d := v.digits_le B
  obtain ⟨F,m,f⟩ := v.mul B B.bits v.mem d (B.idBound v.mem)
  obtain ⟨J,jm,j⟩ := v.mul B v.mem B.nat (B.idBound v.mem) (v.omega_le B)
  have z := B.transitive B.bits zero_digit
  have o := B.transitive B.bits one_digit
  let L := relation (prod b omega) b (fun x y => ∃ t ∈ M, pair x t ∈ J ∧
    ∃ a ∈ M, a = pair ∅ t ∧ pair a y ∈ F)
  let R := relation b b (fun x y => ∃ a ∈ M, a = pair one x ∧ pair a y ∈ F)
  have lm : L ∈ M := B.rel (B.space.prod v.mem B.nat) v.mem (by internal_def)
  have rm : R ∈ M := B.rel v.mem v.mem (by internal_def)
  refine ⟨L,lm,R,rm,⟨⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩,⟨⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩,?_⟩
  · intro x t
    obtain ⟨p,r,_⟩ := j.1.2 _ t
    have a := (pair_mem_prod.mp (j.1.1 r)).2
    have u := B.transitive v.mem a
    obtain ⟨y,s,_⟩ := f.1.2 _ (pair_mem_prod.mpr ⟨zero_digit,a⟩)
    refine ⟨_,rel_mem.mpr ⟨t,(pair_mem_prod.mp (f.1.1 s)).2,_,u,r,_,B.space.pairing z u,rfl,s⟩,?_⟩
    intro y' e
    obtain ⟨_,_,_,_,r',_,_,rfl,s'⟩ := rel_mem.mp e
    exact func_single f.1 (func_single j.1 r' r ▸ s') s
  · intro x y z a b
    obtain ⟨_,_,_,_,r,_,_,rfl,s⟩ := rel_mem.mp a
    obtain ⟨_,_,_,_,r',_,_,rfl,s'⟩ := rel_mem.mp b
    exact j.2 _ _ _ r ((pair_inj.mp (f.2 _ _ _ s' s)).2 ▸ r')
  · intro x t
    obtain ⟨y,s,_⟩ := f.1.2 _ (pair_mem_prod.mpr ⟨one_digit,t⟩)
    refine ⟨_,rel_mem.mpr ⟨t,(pair_mem_prod.mp (f.1.1 s)).2,
      _,B.space.pairing o (B.transitive v.mem t),rfl,s⟩,?_⟩
    intro y' e
    obtain ⟨_,_,_,_,rfl,s'⟩ := rel_mem.mp e
    exact func_single f.1 s' s
  · intro x y z a b
    obtain ⟨_,_,_,_,rfl,s⟩ := rel_mem.mp a
    obtain ⟨_,_,_,_,rfl,s'⟩ := rel_mem.mp b
    exact (pair_inj.mp (f.2 _ _ _ s s')).2
  intro x y z a b
  obtain ⟨_,_,_,_,_,_,_,rfl,s⟩ := rel_mem.mp a
  obtain ⟨_,_,_,_,rfl,s'⟩ := rel_mem.mp b
  exact zero_ne_one (pair_inj.mp (f.2 _ _ _ s s')).1

end IU1634.Internal
