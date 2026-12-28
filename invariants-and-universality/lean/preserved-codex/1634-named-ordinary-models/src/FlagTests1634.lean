import JointTests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a X D L N : ZFSet.{u}}

include B in
theorem flag_tests (v : StepBound M omega a) (dm : D ∈ M) (r : Ranked M X)
    (lm : L ∈ M) (nm : N ∈ M) (l : BoundedRows M omega D X L) (n : BoundedRows M omega D X N)
    (s : ∀ p ∈ D, ∀ x ∈ X, pair p x ∈ L → pair p x ∈ N → False) :
    ∃ Y F H, Tests M a D Y F H ∧ ∀ p ∈ D, ∀ q ∈ D,
      Dispute X L N p q ∨ Dispute X L N q p → Dispute Y F H p q := by
  have lift {R} (t : BoundedRows M omega D X R) : BoundedRows M a D X R := by
    intro p i
    obtain ⟨U,m,d,h,k⟩ := t p i
    exact ⟨U,m,d,B.compose m v.mem h (v.smaller B).2,k⟩
  have e : Tests M a D X L N := ⟨r,lm,nm,lift l,n,s⟩
  have f : Tests M a D X N L := ⟨r,nm,lm,lift n,l,fun _ i _ j k g => s _ i _ j g k⟩
  obtain ⟨t,j⟩ := e.combine B (v.square B) dm f
  refine ⟨_,_,_,t,fun p a q b d => j p a q b ?_⟩
  exact d.imp_right fun ⟨x,h,k,l⟩ => ⟨x,h,l,k⟩

variable {b c t : ZFSet.{u}} (P : Plain M a b c)

def Leads (M d p : ZFSet.{u}) := ∃ q ∈ M, d = pair p q

def AddFlag (M j d x : ZFSet.{u}) :=
  ∃ p ∈ M, Leads M d p ∧ pair x j ∈ p

theorem lead_unique {d p p'} (x : Leads M d p) (y : Leads M d p') : p = p' := by
  obtain ⟨_,_,rfl⟩ := x
  obtain ⟨_,_,u⟩ := y
  exact (pair_inj.mp u).1

include B P in
theorem add_tests (v : Levels M l a b c t) (dm : D ∈ M) (sub : D ⊆ P.full.carrier) :
    ∃ Y F H, Tests M a D Y F H ∧ ∀ p ∈ D, ∀ q ∈ D, ∀ r s,
      Leads M p r → Leads M q s → Clash (r : Set ZFSet.{u}) (s : Set ZFSet.{u}) →
      Dispute Y F H p q := by
  let X := prod b omega
  have k := v.steps B
  have w := k.2.2.base
  have rx := w.rank (B.space.prod w.mem B.nat)
    (w.mul B w.mem B.nat (B.idBound w.mem) (w.omega_le B))
  let L := fun j => relation D X (AddFlag M j)
  have m {j} (e : j ∈ digits) : L j ∈ M := by
    have u := B.transitive B.bits e
    exact B.rel dm rx.1 (by unfold AddFlag Leads; internal_def)
  have typed {p r} (u : p ∈ D) (l : Leads M p r) : r ∈ P.add.carrier := by
    obtain ⟨_,_,rfl⟩ := l
    exact (pair_mem_prod.mp (P.last.carrier ▸ sub u : _ ∈ prod P.add.carrier P.locked.carrier)).1
  have small (j) : BoundedRows M omega D X (L j) := by
    intro p e
    obtain ⟨x,q,h⟩ := P.last.unpack ⟨_,sub e⟩
    have l : Leads M p x.val := ⟨_,P.locked.down P.locked.carrier_mem q.property,congrArg Subtype.val h⟩
    obtain ⟨_,A,am,t,⟨n,nm,i⟩,f⟩ := (P.reals.cond _).mp x.property
    exact ⟨A,am,t,B.compose am B.nat i (B.below_sub (B.transitive B.nat nm) B.nat
      (fun _ y => B.natInfinite.1.1.1 _ nm _ y)),fun _ _ a => by
        obtain ⟨_,_,_,_,l',g⟩ := rel_mem.mp a
        rw [lead_unique l' l] at g
        exact (pair_mem_prod.mp (f.1 g)).1⟩
  have dis (p) (e : p ∈ D) (x) (_ : x ∈ X) (u : pair p x ∈ L ∅) (t : pair p x ∈ L one) :
      False := by
    obtain ⟨_,_,r,_,l,g⟩ := rel_mem.mp u
    obtain ⟨_,_,_,_,h,f⟩ := rel_mem.mp t
    rw [lead_unique h l] at f
    obtain ⟨_,_,k⟩ := P.reals.typed ⟨_,typed e l⟩
    exact zero_ne_one (func_single k g f)
  obtain ⟨Y,F,H,h,f⟩ := flag_tests B k.1 dm rx (m zero_digit) (m one_digit) (small _) (small _) dis
  refine ⟨_,_,_,h,?_⟩
  intro p i q j r s u t z
  obtain ⟨x,d,e,di,ei,a,g,ne⟩ := z
  have rm := typed i u
  have sm := typed j t
  obtain ⟨_,t',l⟩ := P.reals.typed ⟨_,rm⟩
  have b := t' (pair_mem_prod.mp (l.1 a)).1
  have left : pair p x ∈ L d := rel_mem.mpr ⟨i,b,r,P.add.down P.add.carrier_mem rm,u,a⟩
  have right : pair q x ∈ L e := rel_mem.mpr ⟨j,b,s,P.add.down P.add.carrier_mem sm,t,g⟩
  apply f _ i _ j
  rcases mem_pair.mp di with rfl|rfl <;> rcases mem_pair.mp ei with rfl|rfl
  · exact (ne rfl).elim
  · exact .inr ⟨_,b,right,left⟩
  · exact .inl ⟨_,b,left,right⟩
  exact (ne rfl).elim

end IU1634.Internal
