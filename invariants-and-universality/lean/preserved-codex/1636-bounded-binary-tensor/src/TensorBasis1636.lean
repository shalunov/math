import TensorSections1636

/-! Successively retain a generator precisely where it is outside the
span of all its predecessors. The coordinate computation is local. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open IU1645 IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {G : GroupName A lam}
   (h : Elementary G p)

theorem double {I : Type} (x : W I) : x+x=0 := by
  ext i
  rw [Finsupp.add_apply,Finsupp.zero_apply]
  exact (show ∀ k : K, k+k=0 by decide) _

theorem combine {I : Type} (x y : W I) : x+y=0 ↔ x=y := by
  constructor
  · intro e
    calc x = x+(y+y) := by rw [double,add_zero]
         _ = y := by rw [← add_assoc,e,zero_add]
  · rintro rfl; exact double _

theorem supp {I : Type} [DecidableEq I] {i : I} {u : W I} (hi : i ∉ u.support) :
    (basis i + u).support = insert i u.support := by
  rw [Finsupp.support_add_eq, basis,Finsupp.support_single _ one_ne_zero,
    Finset.singleton_union]
  rw [basis,Finsupp.support_single _ one_ne_zero,Finset.disjoint_singleton_left]
  exact hi

namespace Section
abbrev Before (i : V) := {u : W V // ∀ j ∈ u.support, j < i}
def fresh (i : V) : A :=
  (⨆ u : Before i, (gen h i).val.agree (sum h u.val).val)ᶜ

def Active (q : A) (u : W V) : Prop := ∀ j ∈ u.support, q ≤ fresh h j

structure Reads (q : A) (x : Point A) (u : W V) : Prop where
  active : Active h q u
  atSum : q ≤ x.agree (sum h u).val

variable {h} {u v : W V} {x y : Point A}

theorem Active.add (hu : Active h q u) (hv : Active h q v) : Active h q (u+v) := by
  intro j hj
  exact (Finset.mem_union.mp (Finsupp.support_add hj)).elim (hu j) (hv j)

theorem Reads.down {b : A} (hx : Reads h q x u) (hb : b ≤ q) :
    Reads h b x u := ⟨fun i hi => hb.trans (hx.active i hi),hb.trans hx.atSum⟩

theorem Reads.move (hx : Reads h q x u) (e : q ≤ y.agree x) :
    Reads h q y u := ⟨hx.active,Test.trans e hx.atSum⟩

theorem Reads.add {z w : Section h} (hq : q ≤ p)
    (hu : Reads h q z.val u) (hv : Reads h q w.val v) :
    Reads h q (z+w).val (u+v) := by
  refine ⟨hu.active.add hv.active,?_⟩
  rw [map_add]
  exact add_congr hq hu.atSum hv.atSum

theorem independent (hq : q ≤ p) (hn : ⊥ < q) (hu : Active h q u)
    (he : q ≤ (sum h u).val.agree G.unit) : u = 0 := by
  by_contra hne
  have hs := Finsupp.support_nonempty_iff.mpr hne
  let i := u.support.max' hs
  have hi : i ∈ u.support := Finset.max'_mem _ _
  let v : Before i := ⟨u.erase i,by
    intro j hj
    rw [Finsupp.support_erase,Finset.mem_erase] at hj
    exact lt_of_le_of_ne (Finset.le_max' _ _ hj.2) hj.1⟩
  have huv : v.val + basis i = u := by
    have eq := Finsupp.erase_add_single i u
    rw [(casesK (u i)).resolve_left (Finsupp.mem_support_iff.mp hi)] at eq
    exact eq
  have he' : q ≤ (sum h u + sum h v.val).val.agree ((0 : Section h) + sum h v.val).val :=
    add_congr hq he (refl _ _)
  have e : sum h u + sum h v.val = gen h i := by
    rw [← map_add, ← huv, add_comm v.val, add_assoc, double, add_zero,sum_basis]
  rw [e,zero_add] at he'
  exact hn.not_ge (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp (hu i hi))
    |>.trans' (le_inf le_rfl (le_iSup_of_le v he')))

theorem Reads.unique (hq : q ≤ p) (hn : ⊥ < q) (hx : Reads h q x u)
    (hy : Reads h q y v) (he : q ≤ x.agree y) : u = v := by
  apply (combine _ _).mp
  apply independent hq hn (hx.active.add hy.active)
  rw [map_add]
  have e := add_congr (z := sum h v) (t := sum h v) hq
    (Test.trans (rev hx.atSum) (Test.trans he hy.atSum)) (refl _ _)
  rw [two] at e
  exact e

def Covered (h : Elementary G p) (x : Point A) : Prop :=
  ∀ q : A, ⊥ < q → q ≤ p → ∃ b : A, ⊥ < b ∧ b ≤ q ∧ ∃ u, Reads h b x u

theorem cover_sum (u : W V) (ih : ∀ j ∈ u.support, Covered h (gen h j).val) :
    Covered h (sum h u).val := by
  induction u using span_ind with
  | zero =>
    intro b hn _
    exact ⟨b,hn,le_rfl,0,fun j hj => by simp at hj,refl _ _⟩
  | step i v hi hv =>
    rw [supp hi] at ih
    rw [map_add,sum_basis]
    intro q hn hq
    obtain ⟨b,hb,bq,u,hu⟩ := ih i (Finset.mem_insert_self ..) q hn hq
    obtain ⟨c,hc,cb,w,hw⟩ := hv (fun j hj => ih _ (Finset.mem_insert_of_mem hj))
      b hb (bq.trans hq)
    exact ⟨c,hc,cb.trans bq,u+w,Reads.add (cb.trans (bq.trans hq)) (hu.down cb) hw⟩

theorem cover_gen (h : Elementary G p) (i : V) : Covered h (gen h i).val := by
  refine wellFounded_lt.induction (C := fun j => Covered h (gen h j).val) i ?_
  · intro i ih q hn hq
    by_cases e : ⊥ < q ⊓ fresh h i
    · refine ⟨_,e,inf_le_left,basis i,?_,?_⟩
      · intro j hj
        rw [basis, Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at hj
        exact hj.symm ▸ (inf_le_right : q ⊓ fresh h i ≤ fresh h i)
      · rw [sum_basis]; exact refl _ _
    have he : q ≤ (fresh h i)ᶜ := le_compl_iff_disjoint_right.mpr
      (disjoint_iff_inf_le.mpr (by by_contra hh; exact e (lt_of_le_not_ge bot_le hh)))
    rw [fresh,compl_compl] at he
    obtain ⟨b,hb,bq,v,hv⟩ := pick hn he
    obtain ⟨c,hc,cb,w,hw⟩ := cover_sum v.val (fun j hj => ih j (v.property j hj))
      b hb (bq.trans hq)
    exact ⟨c,hc,cb.trans bq,w,hw.move (cb.trans hv)⟩

theorem decompose (h : Elementary G p) (hn : ⊥ < q) (hq : q ≤ p) (hx : G.has q x) :
    ∃ b : A, ⊥ < b ∧ b ≤ q ∧ ∃ u, Reads h b x u := by
  obtain ⟨b,hb,bq,i,hi⟩ := Semi.Nodes.decide_point x hn
  obtain ⟨c,hc,cb,u,hu⟩ := cover_gen h i b hb (bq.trans hq)
  exact ⟨c,hc,cb.trans bq,u,hu.move (rev (cb.trans (gen_at h (bq.trans hq) (bq.trans hx) hi)))⟩

end Section
end IU.Model1636.Hosts.Binary
