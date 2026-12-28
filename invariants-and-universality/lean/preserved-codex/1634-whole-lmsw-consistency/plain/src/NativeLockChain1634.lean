import NativePayload1634

/-! The two-tier block and the plain product both have the internal
aleph-three chain condition. -/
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

variable {v : Scale V}

theorem lock_merge (a : (block v).valid p) (b : (block v).valid q)
    (i : Match V V.omegaTwo (π₀ V p) (π₀ V q)) (j : Match V V.omegaTwo (π₁ V p) (π₁ V q)) :
    Compatible (block v) p q := by
  have x := unpack a
  have y := unpack b
  have f := merge_match (inf_one V) V.laws.omegaTwo_spec x.1 y.1 i
  have g := merge_match ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec x.2.1 y.2.1 j
  have s : V.sub (join V (π₁ V (π₁ V p)) (π₁ V (π₁ V q)))
      (join V (π₁ V (π₀ V p)) (π₁ V (π₀ V q))) := by
    intro t ht
    exact (join_iff _ _ _ _).mpr (((join_iff _ _ _ _).mp ht).imp (x.2.2.2 _) (y.2.2.2 _))
  exact ⟨_,refine_pair f.1 g.1 a (by rw [π₁_pair,π₁_pair]; exact s),
    refine_pair f.2 g.2 b (by rw [π₁_pair,π₁_pair]; exact s)⟩

theorem lock_signed (v : Scale V) : SignedOrder (block v) V.omegaOne := by
  obtain ⟨s,f⟩ := row_mask v (inf_one V) V.laws.omegaTwo_spec (V.refl_bound _)
  obtain ⟨t,g⟩ := row_mask v ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
    (sub_bound (inf_sub (inf_one V)))
  let a : Mask V V.omegaOne (block v).valid :=
    s.pull (fieldDF V false) (fun _ h => (unpack h).1)
  let b : Mask V V.omegaOne (block v).valid :=
    t.pull (fieldDF V true) (fun _ h => (unpack h).2.1)
  obtain ⟨m,u⟩ := Mask.together (inf_one V) a b
  apply Mask.signed m
  intro x y i j h
  obtain ⟨l,r⟩ := u _ _ h
  exact lock_merge i j (f _ _ (unpack i).1 (unpack j).1 l)
    (g _ _ (unpack i).2.1 (unpack j).2.1 r)

theorem lift_signed {P : Poset V} (a : SignedOrder P k) (l : V.AtMost k K) :
    SignedOrder P K := by
  obtain ⟨X,L,N,h⟩ := a
  refine ⟨X,L,N,h.pos,h.neg,?_,h.separate,h.oppose⟩
  intro p hp
  obtain ⟨⟨Y,t,i⟩,⟨Z,w,j⟩⟩ := h.small _ hp
  exact ⟨⟨_,IU16410.ZFCModel.trans t l,i⟩,_,IU16410.ZFCModel.trans w l,j⟩

theorem plain_chain (D : Orders v) :
    Chain (block v) V.omegaTwo ∧ Chain D.plain V.omegaTwo := by
  have s := lock_signed v
  have i := inf_one V
  have a := lift_signed (signed_grid V D.grid) (sub_bound (inf_sub i))
  exact ⟨signed_chain s i V.laws.omegaTwo_spec v.third.1 v.second v.third.2,
    signed_chain (signed_pair i a s) i V.laws.omegaTwo_spec v.third.1 v.second v.third.2⟩

theorem plain_three {D : Orders v} (a : D.Choices) :
    (carrier D.ground_codes.plain a.minimal.full (V.ordered V.empty (base V))).Card
      (inc a.minimal.full (V.ordered V.empty (base V)) v.c) :=
  chain_preserves _ _ a.top₀ (plain_chain D).2 (inf_two V) v.third.1.1 v.third.1.2.1

end Lock
end
end IU1634.Native
