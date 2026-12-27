import GreedyBase16410

/-! Successive minimum selection in the interpreted class. Each projected
set of available labels or arguments is obtained by internal separation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A r : Obj M}

theorem least_label (o : M.Ordinal I.val) (P : Obj M → Prop)
    (p : Formula) (s : Nat → Obj M)
    (e : ∀ x, p.holds (mem M) (push x s) ↔ P x) (h : ∃ x, mem M x I ∧ P x) :
    ∃ x, mem M x I ∧ M.Ordinal x.val ∧ P x ∧ ∀ y, mem M y I → P y → ¬ mem M y x := by
  obtain ⟨B,b⟩ := obj_separation p s I
  have spec (x) : mem M x B ↔ mem M x I ∧ P x :=
    (b _).trans (and_congr Iff.rfl (e _))
  obtain ⟨z,m,u⟩ := h
  have ne : B ≠ emptyL M := by
    intro q
    have v := (spec _).mpr ⟨m,u⟩
    rw [q] at v
    exact M.laws.empty_spec _ v
  obtain ⟨x,v,g⟩ := obj_foundation B ne
  obtain ⟨a,l⟩ := (spec x).mp v
  exact ⟨x,a,ord_mem o a,l,fun y n w k => g y k ((spec y).mpr ⟨n,w⟩)⟩

theorem least_argument (iw : IWO M A r) (P : Obj M → Prop)
    (p : Formula) (s : Nat → Obj M) (e : ∀ x, p.holds (mem M) (push x s) ↔ P x)
    (h : ∃ x, mem M x A ∧ P x) :
    ∃ x, mem M x A ∧ P x ∧ ∀ y, mem M y A → P y → ¬ hit M r y x := by
  obtain ⟨B,b⟩ := obj_separation p s A
  have spec (x) : mem M x B ↔ mem M x A ∧ P x :=
    (b _).trans (and_congr Iff.rfl (e _))
  obtain ⟨z,m,u⟩ := h
  obtain ⟨x,v,g⟩ := iw.2.2.2 B (fun y a => ((spec y).mp a).1) ⟨z,(spec _).mpr ⟨m,u⟩⟩
  obtain ⟨a,l⟩ := (spec x).mp v
  exact ⟨x,a,l,fun y n w => g y ((spec y).mpr ⟨n,w⟩)⟩

theorem least_allowed (iw : IWO M A r) (o : M.Ordinal I.val)
    (d : ∃ i x y z, Allowed M U I T A i x y z) :
    ∃ i x y z, Allowed M U I T A i x y z ∧
      ∀ j u v w, Allowed M U I T A j u v w → ¬ Earlier M r j u v i x y := by
  have a : Test M (fun s => ∃ x y z, Allowed M (s 1) (s 2) (s 3) (s 4) (s 0) x y z) := by
    apply Test.some; apply Test.some; apply Test.some; apply test_allowed
  obtain ⟨p,e⟩ := a
  obtain ⟨j,u,v,w,t⟩ := d
  let s := push U (push I (push T (fun _ => A)))
  obtain ⟨i,_,_,⟨x,y,z,q⟩,li⟩ := least_label o (fun i => ∃ a b c, Allowed M U I T A i a b c)
    p s (fun _ => e _) ⟨j,t.1,u,v,w,t⟩
  have b : Test M (fun f => ∃ a c, Allowed M (f 2) (f 3) (f 4) (f 5) (f 1) (f 0) a c) := by
    apply Test.some; apply Test.some; apply test_allowed
  obtain ⟨p',e'⟩ := b
  obtain ⟨X,_,⟨Y,Z,Q⟩,lx⟩ := least_argument iw
    (fun X => ∃ a c, Allowed M U I T A i X a c) p' (push i s) (fun _ => e' _)
    ⟨x,q.2.1,y,z,q⟩
  have c : Test M (fun f => ∃ a, Allowed M (f 3) (f 4) (f 5) (f 6) (f 2) (f 1) (f 0) a) := by
    apply Test.some; apply test_allowed
  obtain ⟨p'',e''⟩ := c
  obtain ⟨y',_,⟨z',q'⟩,ly⟩ := least_argument iw (fun y' => ∃ a, Allowed M U I T A i X y' a)
    p'' (push X (push i s)) (fun _ => e'' _) ⟨Y,Q.2.2.1,Z,Q⟩
  refine ⟨i,X,y',z',q',?_⟩
  rintro j' u' v' w' t' (m | ⟨rfl,m | ⟨rfl,m⟩⟩)
  · exact li _ t'.1 ⟨_,_,_,t'⟩ m
  · exact lx _ t'.2.1 ⟨_,_,t'⟩ m
  exact ly _ t'.2.2.1 ⟨_,t'⟩ m

theorem greedy_closed (iw : IWO M A r) (o : M.Ordinal I.val)
    (h : ∀ z, ¬ Greedy M U I T A r z) :
    (∀ i, mem M i I → mem M i U → mem M i A) ∧
    ∀ i x y z, mem M i I → mem M x A → mem M y A → mem M z U →
      Derive M T i x y z → mem M z A := by
  have all : ¬∃ i, mem M i I ∧ mem M i U ∧ ¬ mem M i A := by
    intro a
    obtain ⟨p,e⟩ := (show Test M (fun s => mem M (s 0) (s 1) ∧ ¬mem M (s 0) (s 2)) from
      by inner16410)
    obtain ⟨i,m,_,⟨b,n⟩,l⟩ := least_label o (fun i => mem M i U ∧ ¬ mem M i A)
      p (push U (fun _ => A)) (fun _ => e _) a
    exact h i ⟨b,n,.inl ⟨m,fun j u v w => l j u ⟨v,w⟩⟩⟩
  refine ⟨fun i a b => Classical.byContradiction fun n => all ⟨i,a,b,n⟩,?_⟩
  intro i x y z a b c d t
  by_contra n
  obtain ⟨j,u,v,w,rw',l⟩ := least_allowed (T := T) (U := U) iw o ⟨i,x,y,z,a,b,c,d,n,t⟩
  exact h w ⟨rw'.2.2.2.1,rw'.2.2.2.2.1,.inr ⟨all,j,u,v,rw',l⟩⟩

end IU16410.Construct.GreedyOrder
