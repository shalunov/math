import GroundCharts1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

/- A deterministic ground recursion coded by finite descending
certificates. Replacement and an external choice sequence are unnecessary. -/
variable (B : Ground M l) {X R S s : ZFSet.{u}}

def succCode (S : ZFSet.{u}) := ∀ n j, pair n j ∈ S ↔ n ∈ omega ∧ j = insert n n

include B in
theorem Ground.steps : ∃ S ∈ M, succCode S := by
  let S := relation omega omega Step
  have e : S ∈ M := relation_mem B.space B.nat B.nat (two B.nat B.nat)
    (Test.Step B.space Slot.new.up Slot.new)
  refine ⟨S,e,fun n j => ?_⟩
  rw [show S = _ from rfl,rel_mem,step_eq]
  exact ⟨fun k => ⟨k.1,k.2.2⟩,fun k => ⟨k.1,k.2.symm ▸ omega_succ k.1,k.2⟩⟩

def Run (M S R s F : ZFSet.{u}) :=
  ∀ i ∈ M, ∀ y ∈ M, pair i y ∈ F → (i = ∅ ∧ y = s) ∨
    ∃ j ∈ M, ∃ x ∈ M, ∃ u ∈ M, pair j i ∈ S ∧ pair j x ∈ F ∧ u = pair j x ∧ pair u y ∈ R

def Reach (M S R s n x : ZFSet.{u}) := ∃ F ∈ M, Run M S R s F ∧ pair n x ∈ F

def Iterates (X R s Z : ZFSet.{u}) :=
  IsFunc omega X Z ∧ pair ∅ s ∈ Z ∧ ∀ n ∈ omega, ∀ x y, pair n x ∈ Z →
    pair (insert n n) y ∈ Z → pair (pair n x) y ∈ R

include B in
theorem Ground.reach (hS : S ∈ M) (hR : R ∈ M) (hs : s ∈ X) (hx : X ∈ M) :
    relation omega X (Reach M S R s) ∈ M := by
  have h := B.transitive hx hs
  have z := B.transitive B.nat omega_zero
  apply B.rel B.nat hx
  unfold Reach Run
  internal_def

theorem previous (hs : succCode S) {n : ℕ} {i}
    (k : pair i (number (n+1)) ∈ S) : i = number n :=
  step_inj (((hs _ _).mp k).2.symm.trans (next_number _))

include B in
theorem Ground.iterate (hx : X ∈ M) (hr : R ∈ M) (hs : s ∈ X)
    (f : IsFunc (prod omega X) X R) : ∃ Z ∈ M, Iterates X R s Z := by
  obtain ⟨S,hS,k⟩ := B.steps
  let Z := relation omega X (Reach M S R s)
  have z := B.transitive B.nat omega_zero
  have seed : pair ∅ s ∈ Z := by
    have e := singleton_in B.space (B.space.pairing z (B.transitive hx hs))
    refine rel_mem.mpr ⟨omega_zero,hs,_,e,?_,mem_singleton.mpr rfl⟩
    exact fun _ _ _ _ a => .inl (pair_inj.mp (mem_singleton.mp a))
  have step {n x y} (a : pair n x ∈ Z) (b : pair (pair n x) y ∈ R) :
      pair (insert n n) y ∈ Z := by
    obtain ⟨hn,_,F,hF,r,t⟩ := rel_mem.mp a
    have hy := (pair_mem_prod.mp (f.1 b)).2
    have j := omega_succ hn
    have e := insert_in B.space (B.space.pairing (B.transitive B.nat j) (B.transitive hx hy)) hF
    refine rel_mem.mpr ⟨j,hy,_,e,?_,mem_insert _ _⟩
    intro i hi v hv h
    rcases mem_insert_iff.mp h with a|a
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp a
      have m := B.transitive hF t
      have xm := B.transitive (B.transitive m (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inr rfl))
      exact .inr ⟨_,B.transitive B.nat hn,_,xm,_,m,(k _ _).mpr ⟨hn,rfl⟩,mem_insert_of_mem _ t,rfl,b⟩
    rcases r i hi v hv a with d|⟨d,w,u,v,o,p,l,m,n,e⟩
    · exact .inl d
    exact .inr ⟨d,w,u,v,o,p,l,mem_insert_of_mem _ m,n,e⟩
  have atNat (n : ℕ) : ∃! x, pair (number n) x ∈ Z := by
    induction n with
    | zero =>
      refine ⟨s,seed,fun y h => ?_⟩
      obtain ⟨_,hy,F,_,a,b⟩ := rel_mem.mp h
      rcases a _ z y (B.transitive hx hy) b with e|⟨j,_,_,_,_,_,e,_⟩
      · exact e.2
      exact (notMem_empty j (show j ∈ (∅ : ZFSet.{u}) from
        ((k _ _).mp e).2.symm ▸ mem_insert j j)).elim
    | succ n ih =>
      obtain ⟨x,a,u⟩ := ih
      have hn := number_mem.{u} n
      obtain ⟨y,b,_⟩ := f.2 _ (pair_mem_prod.mpr ⟨hn,(rel_mem.mp a).2.1⟩)
      refine ⟨y,step a b,fun t ht => ?_⟩
      obtain ⟨hi,hv,F,hF,r,c⟩ := rel_mem.mp ht
      rcases r _ (B.transitive B.nat hi) t (B.transitive hx hv) c with e|⟨j,_,w,_,o,_,e,d,eq,v⟩
      · exact (notMem_empty _ (e.1 ▸ (show number.{u} n ∈ number (n+1) from mem_insert (number n) (number n)))).elim
      have ej := previous k e
      subst j; subst o
      have hw := (pair_mem_prod.mp (pair_mem_prod.mp (f.1 v)).1).2
      have ew := u w (rel_mem.mpr ⟨hn,hw,F,hF,r,d⟩)
      subst w
      exact func_single f v b
  have funZ : IsFunc omega X Z := by
    refine ⟨fun _ h => (mem_sep.mp h).1,fun n hn => ?_⟩
    obtain ⟨i,rfl⟩ := numbered hn
    exact atNat i
  refine ⟨Z,B.reach hS hr hs hx,funZ,seed,?_⟩
  intro i hi x y a b
  obtain ⟨t,e,_⟩ := f.2 _ (pair_mem_prod.mpr ⟨hi,(rel_mem.mp a).2.1⟩)
  exact func_single funZ (step a e) b ▸ e

end IU1634.Internal
