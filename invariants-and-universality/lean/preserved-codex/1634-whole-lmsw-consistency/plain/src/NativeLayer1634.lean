import NativeLockChain1634

/-! A projection for the second-cardinal argument. The bound only
requires compatibility tests on normalized conditions with comparable
projections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {P Q : Poset V}

def ClosedAt (Q : Poset V) (k : V.obj) :=
  ∀ p, Q.valid p → ∀ A, V.AtMost A k → (∀ q, V.mem q A → Refines Q q p) →
    Descending Q A → ∃ r, Refines Q r p ∧ ∀ q, V.mem q A → Refines Q r q

structure Layer (P Q : Poset V) where
  top : V.obj → V.obj
  formula : InternalFn V top
  valid : ∀ p, P.valid p → Q.valid (top p)
  mono : ∀ p q, Refines P p q → Refines Q (top p) (top q)
  lift : ∀ p r, P.valid p → Refines Q r (top p) → ∃ s, Refines P s p ∧ top s = r
  clean : V.obj → Prop
  test : Internal3 V (fun p _ _ => clean p)
  dense : ∀ p, P.valid p → ∃ q, Refines P q p ∧ clean q
  mask : Mask V V.omega (fun p => P.valid p ∧ clean p)
  sound : ∀ p q, P.valid p → P.valid q → clean p → clean q →
    Comparable Q (top p) (top q) → mask.Fits p q → Compatible P p q

open IU1634.Syntax.LMSW (tri)
namespace Layer
variable {o a S : V.obj} (l : Layer P Q)

def item (p o a A B t : V.obj) :=
  Refines P (π₀ V t) p ∧ l.clean (π₀ V t) ∧ V.mem (arg V t) A ∧ V.mem (res V t) B ∧
    mark P o a (π₀ V t) (arg V t) (res V t)

def apart (t u : V.obj) :=
  Comparable Q (l.top (π₀ V t)) (l.top (π₀ V u)) ∧
    (arg V t = arg V u → ¬ Compatible P (π₀ V t) (π₀ V u))

theorem maximal_items (c : Coded V P) (d : Coded V Q) (p o a A B : V.obj) :
    ∃ S, (∀ t, V.mem t S → l.item p o a A B t) ∧
      (∀ t u, V.mem t S → V.mem u S → t ≠ u → l.apart t u) ∧
      ∀ t x y, Refines P t p → l.clean t → V.mem x A → V.mem y B → mark P o a t x y →
        (∀ u, V.mem u S → l.apart (tri V.toSets t x y) u) → V.mem (tri V.toSets t x y) S := by
  obtain ⟨D,_,w,_⟩ := c
  have c : Coded V P := ⟨_,_,w,by assumption⟩
  obtain ⟨T,g⟩ := V.cartesian A B
  obtain ⟨U,h⟩ := V.cartesian D T
  obtain ⟨Y,m⟩ := V.defineSet U (l.item p o a A B) (by
    have i := fieldDF V false (DF.input V)
    have j := argDF V (DF.input V)
    have k := resDF V (DF.input V)
    exact (refinesDP c i (DF.const _ p)).both ((l.test i i i).both
      ((DP.mem j (DF.const _ A)).both ((DP.mem k (DF.const _ B)).both (markDP c _ _ i j k)))))
  have dp : Bin V l.apart := by
    have i := fieldDF V false (DF.here (singleC V)).up
    have j := fieldDF V false (DF.here (bindC (singleC V)))
    unfold apart Comparable Compatible
    apply DP.both
    · exact (refinesDP d (l.formula i) (l.formula j)).either (refinesDP d (l.formula j) (l.formula i))
    apply DP.imp (DP.eq (argDF V (DF.here _).up) (argDF V (DF.here _)))
    apply DP.neg
    apply DP.some
    exact (refinesDP c (DF.here _) i.up).both (refinesDP c (DF.here _) j.up)
  obtain ⟨S,s,r,b⟩ := maximal Y dp (fun _ _ _ _ a => ⟨a.1.symm,fun g k => a.2 g.symm k.symm⟩)
  refine ⟨S,fun _ j => ((m _).mp (s _ j)).2,r,?_⟩
  intro t x y ht l' hx hy k
  apply b
  refine (m _).mpr ⟨(h _).mpr ⟨_,_,(w _).mpr ht.1,(g _).mpr ⟨_,_,hx,hy,rfl⟩,rfl⟩,?_⟩
  simp only [item,tri,arg,res,π₀_pair,π₁_pair]
  exact ⟨ht,l',hx,hy,k⟩

theorem item_bound (v : Scale V) (sz : V.AtMost A V.omegaOne)
    (s : ∀ t, V.mem t S → l.item p o a A B t)
    (r : ∀ t u, V.mem t S → V.mem u S → t ≠ u → l.apart t u) :
    V.AtMost S V.omegaOne := by
  obtain ⟨F,f⟩ := V.defineRel A S (fun x t => x = arg V t)
    (DP.eq (DF.here _).up (argDF V (DF.here _)))
  apply cover_bound (r:=F) (inf_one V) sz
  · intro t ht
    have u := (s _ ht).2.2.1
    exact ⟨_,u,(f.2 _ _ u ht).mpr rfl⟩
  intro x hx C k
  have sub : V.sub C S := fun _ h => ((k _).mp h).1
  let m : Mask V V.omega (fun t => V.mem t S) := l.mask.pull (fieldDF V false)
    (fun _ h => ⟨(s _ h).1.1,(s _ h).2.1⟩)
  apply Mask.bound ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec V.laws.omegaTwo_spec
    v.first v.second m sub
  intro i j hi hj a
  by_contra ne
  have d := r _ _ (sub _ hi) (sub _ hj) ne
  have eq (i) (u : V.mem i C) := (f.2 _ _ hx (sub _ u)).mp ((k _).mp u).2
  have ti := s _ (sub _ hi)
  have tj := s _ (sub _ hj)
  exact d.2 ((eq _ hi).symm.trans (eq _ hj)) (l.sound _ _ ti.1.1 tj.1.1 ti.2.1 tj.2.1 d.1 a)

end Layer
end Lock
end
end IU1634.Native
