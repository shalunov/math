import OldFunctions1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {a b c t I S X : ZFSet.{u}} {P : InternalForcing M}
    {G : Set P.Conditions} (B : Ground M l)

def flag (I S : ZFSet.{u}) :=
  relation I digits (fun x y => (x ∈ S ∧ y = one) ∨ (¬ x ∈ S ∧ y = ∅))

theorem flag_in (U : Space M) (hi : I ∈ M) (hs : S ∈ M) (hd : digits.{u} ∈ M) :
    flag I S ∈ M ∧ IsFunc I digits (flag I S) := by
  unfold flag
  have w := (two (U.down hd one_digit) (U.down hd zero_digit)).cons hs
  have v := (w.cons hd).cons hi
  have k := Test.mem Slot.new.up (parameter v 2).up.up
  refine ⟨relation_mem U hi hd w ((k.and (Test.eq Slot.new (parameter v 3).up.up)).or
    (k.not.and (Test.eq Slot.new (parameter v 4).up.up))),
    fun _ h => (mem_sep.mp h).1,fun x hx => ?_⟩
  by_cases e : x ∈ S
  · exact ⟨one,rel_mem.mpr ⟨hx,one_digit,.inl ⟨e,rfl⟩⟩,
      fun _ h => ((rel_mem.mp h).2.2.resolve_right (fun f => f.1 e)).2⟩
  exact ⟨∅,rel_mem.mpr ⟨hx,zero_digit,.inr ⟨e,rfl⟩⟩,
    fun _ h => ((rel_mem.mp h).2.2.resolve_left (fun f => e f.1)).2⟩

include B in
theorem old_subsets (v : Levels M l a b c t) (u : IsCohen M t a P) (g : Generic P G)
    (hi : I ∈ M) (k : Below M I omega) (hs : S ∈ extension P G) (d : S ⊆ I) : S ∈ M := by
  have inc := stock_in_extension P g B.axioms.basic
  obtain ⟨m,h⟩ := flag_in (generic_space B.axioms g) (inc hi) hs (inc B.bits)
  have f := old_functions B v u g hi B.bits k m h
  have o := B.transitive B.bits one_digit
  have eq : S = ZFSet.sep (fun x => pair x one ∈ flag I S) I := by
    apply ZFSet.ext
    intro x
    rw [mem_sep,flag,rel_mem]
    exact ⟨fun a => ⟨d a,d a,one_digit,.inl ⟨a,rfl⟩⟩,fun a =>
      (a.2.2.2.resolve_right (fun b => zero_ne_one b.2.symm)).1⟩
  exact eq.symm ▸ B.sep hi (f := fun x => pair x one ∈ flag I S) (by internal_def)

include B in
theorem prep_CH (v : Levels M l a b c t) (u : IsCohen M t a P) (g : Generic P G) :
    PowerSize (extension P G) omega a := by
  have inc := stock_in_extension P g B.axioms.basic
  obtain ⟨A,ha,w,f,hf,h⟩ := v.first.2.2
  refine ⟨A,inc ha,fun x hx => ⟨fun k => (w x (B.transitive ha k)).mp k,fun k =>
    (w x (old_subsets B v u g B.nat (B.below_sub B.nat B.nat (fun _ y => y)) hx k)).mpr k⟩,
    f,inc hf,h⟩

end IU1634.Internal
