import CanvasTrim1634
import Iteration16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}

variable {P : Poset V} {D : V.obj → V.obj → Prop}

theorem simultaneous (c : Coded V P) (cl : Closed P) (f : Internal2 V D)
    (s : V.AtMost A V.omega) (hp : P.valid p)
    (dense : ∀ x, V.mem x A → ∀ t, Refines P t p → ∃ q, Refines P q t ∧ D x q)
    (mono : ∀ x, V.mem x A → ∀ t q, Refines P q t → D x t → D x q) :
    ∃ q, Refines P q p ∧ ∀ x, V.mem x A → D x q := by
  obtain ⟨B,_,b,_⟩ := id c
  obtain ⟨Y,y⟩ := V.cartesian A B
  obtain ⟨L,l⟩ := V.defineSet Y (fun z => Refines P (π₁ V z) p ∧ D (π₀ V z) (π₁ V z))
    ((refinesDP c (fieldDF V true (DF.input _)) (DF.const _ p)).both
      (f (fieldDF V false (DF.input _)) (fieldDF V true (DF.input _))))
  let R := fun u v => π₀ V u ≠ π₀ V v ∧ Comparable P (π₁ V u) (π₁ V v)
  have a : Bin V R := by
    have i := fieldDF V true (DF.here (singleC V)).up
    have j := fieldDF V true (DF.here (bindC (singleC V)))
    exact (DP.eq (fieldDF V false (DF.here _).up) (fieldDF V false (DF.here _))).neg.both
      ((refinesDP c i j).either (refinesDP c j i))
  obtain ⟨S,u,v,m⟩ := maximal L a (fun _ _ _ _ h => ⟨Ne.symm h.1,h.2.symm⟩)
  have parts (t) (h : V.mem t S) : V.mem (π₀ V t) A ∧ V.mem (π₁ V t) B ∧
      Refines P (π₁ V t) p ∧ D (π₀ V t) (π₁ V t) := by
    obtain ⟨i,j⟩ := (l _).mp (u t h)
    obtain ⟨_,_,w,e,rfl⟩ := (y _).mp i
    exact ⟨by rwa [π₀_pair],by rwa [π₁_pair],j⟩
  obtain ⟨F,k⟩ := V.defineRel S A (fun t i => i = π₀ V t)
    (DP.eq (DF.here _) (fieldDF V false (DF.here _).up))
  have n : V.AtMost S A := by
    apply disjoint_codes k (fun _ h => ⟨_,(parts _ h).1,rfl⟩)
    intro t w _ i j _ x y
    exact Classical.byContradiction fun ne => (v t w i j ne).1 (x.symm.trans y)
  obtain ⟨C,r,w⟩ := image_sub (fieldDF V true) S B (fun _ h => (parts _ h).2.1)
  obtain ⟨q,e,g⟩ := cl p hp C (IU16410.ZFCModel.trans w (IU16410.ZFCModel.trans n s))
    (by intro x hx; obtain ⟨_,i,rfl⟩ := (r _).mp hx; exact (parts _ i).2.2.1) (by
      intro x t hx ht
      obtain ⟨i,a,rfl⟩ := (r _).mp hx
      obtain ⟨j,b,rfl⟩ := (r _).mp ht
      by_cases eq : i = j
      · subst j; exact .inl (self (parts _ a).2.2.1.1)
      exact (v _ _ a b eq).2)
  refine ⟨q,e,?_⟩
  intro x hx
  by_contra no
  have ne (i) (hi : V.mem i S) : x ≠ π₀ V i := by
    rintro rfl
    exact no (mono _ hx _ _ (g _ ((r _).mpr ⟨_,hi,rfl⟩)) (parts _ hi).2.2.2)
  obtain ⟨t,tq,d⟩ := dense _ hx _ e
  have hit : V.mem (V.ordered x t) S := by
    apply m
    · apply (l _).mpr
      rw [π₀_pair,π₁_pair]
      exact ⟨(y _).mpr ⟨_,_,hx,(b _).mpr tq.1,rfl⟩,tq.trans e,d⟩
    intro i hi
    unfold R
    rw [π₀_pair,π₁_pair]
    exact ⟨ne _ hi,.inl (tq.trans (g _ ((r _).mpr ⟨_,hi,rfl⟩)))⟩
  exact ne _ hit (π₀_pair _ _ _).symm

end Canvas
end
end IU1634.Native
