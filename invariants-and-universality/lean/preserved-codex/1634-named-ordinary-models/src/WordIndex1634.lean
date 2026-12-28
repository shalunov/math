import LockedWords1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a c X W H : ZFSet.{u}} (U : Space M)

def HasWord (a c F W i z : ZFSet.{u}) :=
  ∃ j ∈ c, pair i j ∈ F ∧ ∀ x ∈ a, x ∈ z ↔ pair j x ∈ W

include U in
theorem word_index (m : a ∈ M) (n : c ∈ M) (p : Pow M a X)
    (wm : W ∈ M) (hm : H ∈ M) (o : OrdinalSet c) (z : ∅ ∈ c)
    (total : ∀ i ∈ c, ∃ j ∈ c, pair i j ∈ H)
    (separate : ∀ i k j l, pair i j ∈ H → pair k l ∈ H → j ∈ c → l ∈ c → i ≠ k →
      ∃ x ∈ a, pair j x ∈ W ∧ pair l x ∉ W) : Below M c X := by
  let F := DefaultLeast c c H
  have f := least_func c H o z
  have fm := least_in U n n z hm
  have use {i j} (g : pair i j ∈ F) : pair i j ∈ H := by
    obtain ⟨u,_,h⟩ := rel_mem.mp g
    exact (h.resolve_right (fun t => t.2 (total i u))).1
  let L := relation c X (HasWord a c F W)
  have t := ((two fm wm).cons m).cons n
  have s := (t.cons p.1).cons n
  have lm : L ∈ M := relation_mem U n p.1 t (Test.someIn U (parameter s 2).up.up
    ((Test.edge U Slot.new.up.up Slot.new (parameter s 4).up.up.up).and
      (Test.every U (parameter s 3).up.up.up ((Test.mem Slot.new Slot.new.up.up).iff
        (Test.edge U Slot.new.up Slot.new (parameter s 5).up.up.up.up)))))
  refine ⟨L,lm,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro i u
    obtain ⟨j,h,_⟩ := f.2 _ u
    have jc := (pair_mem_prod.mp (f.1 h)).2
    let A := ZFSet.sep (fun x => pair j x ∈ W) a
    have y := two (U.down n jc) wm
    have am : A ∈ M := coded U m y (Test.edge U (parameter y 0) input (parameter y 1))
    have k (x) (t : x ∈ a) : x ∈ A ↔ pair j x ∈ W := mem_sep.trans (and_iff_right t)
    refine ⟨_,rel_mem.mpr ⟨u,(p.2 _).mpr ⟨am,fun _ e => (mem_sep.mp e).1⟩,j,jc,h,k⟩,?_⟩
    intro B e
    obtain ⟨_,b,_,_,q,d⟩ := rel_mem.mp e
    obtain rfl := func_single f h q
    have same (x) (l : x ∈ a) := (d _ l).trans (k _ l).symm
    exact ZFSet.ext fun _ => ⟨fun g => (same _ (((p.2 _).mp b).2 g)).mp g,
      fun g => (same _ (mem_sep.mp g).1).mpr g⟩
  intro i k B l r
  obtain ⟨_,_,j,u,h,d⟩ := rel_mem.mp l
  obtain ⟨_,_,j',w,h',d'⟩ := rel_mem.mp r
  by_contra ne
  obtain ⟨x,t,a,b⟩ := separate _ _ _ _ (use h) (use h') u w ne
  exact b ((d' _ t).mp ((d _ t).mpr a))


variable (B : Ground M l) {b t : ZFSet.{u}} {P : Plain M a b c} {G : Set P.full.Conditions}

include B in
theorem plain_lower (v : Levels M l a b c t) (g : Generic P.full G)
    (p : Pow (extension P.full G) a X) : Below (extension P.full G) c X := by
  obtain ⟨H,h⟩ := reserve_exists B v g
  obtain ⟨W,m,w⟩ := words_exist B v g
  have inc := stock_in_extension P.full g B.axioms.basic
  have k := (v.steps B).2.2.square B
  refine word_index (generic_space B.axioms g) (inc v.first.1) (inc v.third.1) p m h.mem
    k.inf.1.1 (k.nat omega_zero) h.total ?_
  intro i j u r y z e d ne
  have t : u ≠ r := fun q => ne (h.disjoint i j u y (q.symm ▸ z))
  obtain ⟨x,l,a,b⟩ := word_separation B v g e d t (h.covers i u y)
  exact ⟨_,l,(w _ e _ l).mpr a,fun f => b ((w _ d _ l).mp f)⟩

include B in
theorem plain_power (v : Levels M l a b c t) (P : Plain M a b c)
    {G : Set P.full.Conditions} (g : Generic P.full G) : PowerSize (extension P.full G) a c := by
  have inc := stock_in_extension P.full g B.axioms.basic
  have r := generic_space B.axioms g
  obtain ⟨X,x⟩ := r.power (inc v.first.1)
  exact ⟨X,x.1,fun z h => (x.2 z).trans ((and_iff_right h).trans Iff.rfl),
    internal_balance r x.1 (inc v.third.1) (plain_upper B v P g x) (plain_lower B v g x)⟩

include B in
theorem plain_arithmetic (v : Levels M l a b c t) (P : Plain M a b c)
    {G : Set P.full.Conditions} (g : Generic P.full G) : DisplayLow (extension P.full G) a b c :=
  (display_iff B v g (P.bank g)).mpr ⟨plain_first B v P g,plain_second B v P g,plain_third B v P g,
    plain_index B v P g,plain_power B v P g⟩

end IU1634.Internal
