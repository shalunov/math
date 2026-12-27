import OpenPull1639

/-! The signed coordinate can freeze a name without restricting the
Cohen coordinate. The obstruction would be an uncountable antichain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

abbrev Ccc (Q : Type) [Preorder Q] := IU1635.CC Q ℵ₀

theorem freeze (cl : SparseSpectrum.ClosedBelow ℵ₁ P) (cc : Ccc Q)
    (t : Index (PosetRO (P × Q)) X) (p : P) :
    ∃ a ≤ p, ∀ b : Q, ∃ c ≤ b, ∃ x, condition (a,c) ≤ t.piece x := by
  classical
  by_contra! bad
  let I := Slot (Order.succ (ℵ₀ : Cardinal.{0}))
  let R (i : I) (v : ∀ j : I, j < i → P × Q) (z : P × Q) :=
    z.1 ≤ p ∧ (∃ x, condition z ≤ t.piece x) ∧
    ∀ j (hj : j < i), z.1 ≤ (v j hj).1 ∧ ¬ SparseNames.Compatible z.2 (v j hj).2
  let make (i : I) (v : ∀ j : I, j < i → P × Q) :=
    if h : ∃ z, R i v z then h.choose else (p,(bad p le_rfl).choose)
  let f : I → P × Q := wellFounded_lt.fix make
  have good (i : I) : R i (fun j _ => f j) (f i) := by
    refine (wellFounded_lt (α := I)).induction (C := fun a => R a (fun j _ => f j) (f a)) i ?_
    intro k ih
    suffices h : ∃ z, R k (fun j _ => f j) z by
      have he : f k = make k (fun j _ => f j) := WellFounded.fix_eq _ _ _
      rw [he]
      dsimp only [make]
      rw [dite_eq_left h]
      exact h.choose_spec
    let s (j : Set.Iio k) := (f j.val).1
    have ha : Antitone s := by
      intro j l hj
      rcases hj.lt_or_eq with e|e
      · exact ((ih l.val l.property).2.2 j.val e).1
      · exact e ▸ le_rfl
    have hs : #(Set.Iio k) < ℵ₁ := by
      rw [← succ_aleph0]
      exact DeltaCount.stage_initial_small k
    obtain ⟨a,hap,hal⟩ := lowerBound_below_wellOrder cl hs s ha
      (fun j => (ih j.val j.property).1)
    obtain ⟨b,hb⟩ := bad a hap
    obtain ⟨z,hz,x,hx⟩ := condition_choose
      (show condition (a,b) ≤ ⨆ x, t.piece x from le_top.trans t.total.ge)
    refine ⟨z,hz.1.trans hap,⟨x,hx⟩,fun j hj =>
      ⟨hz.1.trans (hal ⟨j,hj⟩),?_⟩⟩
    rintro ⟨c,hc,hcj⟩
    obtain ⟨y,hy⟩ := (ih j hj).2.1
    exact hb c (hc.trans hz.2) y ((condition_mono
      (show (a,c) ≤ f j from ⟨hal ⟨j,hj⟩,hcj⟩)).trans hy)
  obtain ⟨i,j,hne,c,hi,hj⟩ := DeltaCount.stage_of_cc cc
    (fun x => ⟨x,le_rfl,le_rfl⟩) (fun i => (f i).2)
  rcases hne.lt_or_gt with h|h
  · exact ((good j).2.2 i h).2 ⟨c,hj,hi⟩
  exact ((good i).2.2 j h).2 ⟨c,hi,hj⟩

theorem slice_below (p : P) (a : PosetRO (P × Q)) :
    fstB P Q (condition p) ⊓ sndB P Q (rightRead a p) ≤ a := by
  apply le_of_positive_dense
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := (roSet_inf _ _ _).mp h
  obtain ⟨u,hu,hup⟩ := (lower_mem_double (principalDown P p) x).mp
    (((left P Q).mem _ (x,y)).mp hx) x le_rfl
  obtain ⟨v,hv,hav⟩ := (lower_mem_double (rightSlice a p) y).mp
    (((right P Q).mem _ (x,y)).mp hy) y le_rfl
  exact ⟨(u,v),⟨hu,hv⟩,(a : LowerSet (P × Q)).lower
    (show (u,v) ≤ (p,v) from ⟨hup,le_rfl⟩) hav⟩

theorem local_read (cl : SparseSpectrum.ClosedBelow ℵ₁ P) (cc : Ccc Q)
    (t : Index (PosetRO (P × Q)) X) (p : P) :
    ∃ a ≤ p, ∃ u : Index (PosetRO Q) X,
      ∀ x, fstB P Q (condition a) ⊓ sndB P Q (u.piece x) ≤ t.piece x := by
  obtain ⟨a,ha,h⟩ := freeze cl cc t p
  let w (x : X) := rightRead (t.piece x) a
  have ht : (⨆ x, w x) = ⊤ := by
    apply top_unique
    apply le_of_positive_dense
    intro b _
    obtain ⟨c,hc,x,hx⟩ := h b
    exact ⟨c,hc,le_iSup w x (rightRead_pos ((condition_le_iff _ _).mp hx))⟩
  exact ⟨a,ha,⟨w,ht,fun _ _ e => rightRead_disjoint a (t.apart e)⟩,fun _ => slice_below _ _⟩

end IU1639.NamedGroup.Successive
