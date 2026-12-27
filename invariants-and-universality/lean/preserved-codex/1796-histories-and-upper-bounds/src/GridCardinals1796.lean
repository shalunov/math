import LengthCompression1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A B C H j P Q : M.obj}

theorem finite_nat (h : M.mem A M.omega) : FiniteSet M A :=
  finite_of_le (M.refl_bound _) h

theorem nonempty_of_ne (h : A ≠ M.empty) : ∃ x, M.mem x A := by
  apply Classical.byContradiction
  intro n
  exact h (M.laws.ext _ _ (fun z => ⟨fun e => (n ⟨z,e⟩).elim,fun e => (M.laws.empty_spec _ e).elim⟩))

theorem into_product (v : M.Product A B P) (h : A ≠ M.empty) : M.AtMost B P := by
  obtain ⟨a,ha⟩ := nonempty_of_ne h
  obtain ⟨T,k⟩ := M.relate B P (M.env a)
    (fun s => s 1 = M.ordered (s 2) (s 0)) (by sets16410)
  change M.Rel B P T (fun x y => y = M.ordered a x) at k
  exact disjoint_codes k (fun _ t => ⟨_,prod_hit v ha t,rfl⟩)
    (fun _ _ _ _ _ _ e f => (ordered_inj (e.symm.trans f)).2)

theorem into_right (v : M.Product A B P) (h : B ≠ M.empty) : M.AtMost A P := by
  obtain ⟨C,c⟩ := M.cartesian B A
  exact ZFCModel.trans (into_product c h) (flip_product c v)

theorem split_last {V T : M.obj} (p : M.Product A (M.succ j) P)
    (v : M.Product A j V) (t : Tagged M V A T) : M.AtMost P T := by
  obtain ⟨F,r⟩ := M.relate P T (push j (push M.empty (M.env M.one)))
    (fun s => (∃ a, s 0 = M.ordered a (s 2) ∧ s 1 = M.ordered (s 4) a) ∨
      s 1 = M.ordered (s 3) (s 0)) (by sets16410)
  change M.Rel P T F (fun x y => (∃ a, x = M.ordered a j ∧ y = M.ordered M.one a) ∨
    y = M.ordered M.empty x) at r
  apply disjoint_codes r
  · intro z hz
    obtain ⟨a,b,ha,hb,rfl⟩ := (p _).mp hz
    rcases (M.mem_succ _ _).mp hb with h|rfl
    · exact ⟨_,(t _).mpr (.inl ⟨_,prod_hit v ha h,rfl⟩),.inr rfl⟩
    · exact ⟨_,(t _).mpr (.inr ⟨_,ha,rfl⟩),.inl ⟨a,rfl,rfl⟩⟩
  · rintro _ _ _ _ _ _ (⟨a,rfl,rfl⟩|rfl) (⟨b,rfl,e⟩|e)
    · rw [(ordered_inj e).2]
    · exact (M.succ_ne M.empty (ordered_inj e).1).elim
    · exact (M.succ_ne M.empty (ordered_inj e).1.symm).elim
    · exact (ordered_inj e).2

/-- For finite internal cardinals A < B and A ≤ j, (j+1) A ≤ j B. -/
theorem grid_ratio (fa : FiniteSet M A) (fb : FiniteSet M B) (fj : M.mem j M.omega)
    (x : StrictCard M A B) (l : M.AtMost A j)
    (p : M.Product A (M.succ j) P) (q : M.Product B j Q) : M.AtMost P Q := by
  obtain ⟨D,N,d,h,t,e⟩ := strict_card_complement fa fb x
  obtain ⟨Y,y⟩ := M.cartesian A j
  obtain ⟨Z,z⟩ := M.cartesian D j
  obtain ⟨C,c⟩ := M.cartesian N j
  have w := finite_product y fa (finite_nat fj)
  obtain ⟨I,_,i⟩ := finite_tagged_sum w fa
  obtain ⟨J,_,k⟩ := finite_tagged_sum w (finite_product z d (finite_nat fj))
  exact ZFCModel.trans (split_last p y i)
    (ZFCModel.trans (tagged_atMost i k (M.refl_bound _) (ZFCModel.trans l (into_product z h)))
    (ZFCModel.trans (sym_bound (tagged_product_distribution t y z c k))
      (product_atMost c q (small_of_equinum e) (M.refl_bound _))))

end IU1796.History
