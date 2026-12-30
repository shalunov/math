import SharpActualEMSliceLimit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B β γ x α X R f T u w : V.obj} {J : V.obj → Prop}

/-- The supplied tail provides addresses only. The diagram is evaluated
directly at a true level of L[x] and the named mark is x itself. -/
theorem sharp_actual_em_direct_mark (og : V.Ordinal γ) (xg : V.sub x γ)
    (ord : ∀ i, J i → V.Ordinal i ∧ V.mem γ i)
    (lim : ∀ i, J i → ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (blocks : longBlocks V J) :
    ∃ σ L i a W g Fixed Key Words Z A Y, J i ∧ J a ∧ V.mem i a ∧
      sharpEMWordRows V x γ σ σ L L i a W W g Fixed Key Words Z A Y ∧
      (∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) → J (V.app g n)) ∧
      (∀ r, sharpEMWordPoint V x (sharpEMWordWitness V γ σ σ L L) r →
        V.Ordinal r ∧ V.mem γ r ∧ ¬ ∃ z, V.mem z r ∧ r = V.succ z) ∧
      longBlocks V (sharpEMWordPoint V x (sharpEMWordWitness V γ σ σ L L)) := by
  obtain ⟨k,ok,bound⟩ := sharp_actual_em_word_blocks_bound V x γ
  have large : ∃ h, V.Ordinal h ∧ (k = h ∨ V.mem k h) ∧ (V.omega = h ∨ V.mem V.omega h) := by
    rcases sharp_actual_em_receiver_compare ok V.omega_ord with eq|lt|gt
    · exact ⟨k,ok,.inl rfl,.inl eq.symm⟩
    · exact ⟨V.omega,V.omega_ord,.inr lt,.inl rfl⟩
    · exact ⟨k,ok,.inl rfl,.inr gt⟩
  obtain ⟨h,oh,kh,wh⟩ := large
  obtain ⟨F,_,fm,step,incr⟩ := blocks (V.succ V.omega) h (sharp_em_succ_ordinal V.omega_ord) oh
  let a := V.app F V.omega
  let i := V.app F (sharpTag V 2)
  have liftN (n : V.obj) (nw : V.mem n V.omega) : V.mem n (V.succ V.omega) :=
    (V.mem_succ _ _).mpr (.inl nw)
  have two := liftN _ (emCompiler_sharp_tag_natural V 2)
  have end' : V.mem V.omega (V.succ V.omega) := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨ji,hi⟩ := step _ two
  obtain ⟨ja,ha⟩ := step _ end'
  obtain ⟨oa,ga⟩ := ord _ ja
  have wa := wh.elim (fun e => e.symm ▸ ha) (oa.1 _ ha _)
  have ki := kh.elim (fun e => e.symm ▸ hi) ((ord _ ji).1.1 _ hi _)
  obtain ⟨W,level,tr,xw,aw,ht⟩ := sharp_actual_em_history_level xg oa ga
  obtain ⟨g,assn,keep⟩ := sharp_actual_em_point_assignment_of_block xw (aw _ ga) fm
    (fun n nw => ⟨aw _ (incr _ _ (liftN _ nw) end' nw),ord _ (step _ (liftN n nw)).1⟩)
    (fun _ _ n m => incr _ _ (liftN _ n) (liftN _ m))
  obtain ⟨O,C,E,S,f,_⟩ := sharp_actual_em_cut_frame oa level
  obtain ⟨σ,t⟩ := actual_type_section V C S g
  have pair : sharpEMPairedRows V x γ σ σ i a W W g :=
    ⟨og,xg,⟨O,C,E,S,f,assn,t⟩,⟨tr,xw,ht,fun _ m => ⟨a,W,oa,level,m⟩⟩,C,E,S,f.2,assn,t⟩
  obtain ⟨Fixed,Key,Words,Z,A,Y,zw,_,_,_,gz,m⟩ := sharp_actual_em_mount_at_seed tr (aw _ ga) xw assn.1
  obtain ⟨L,ls⟩ := sharp_actual_em_word_section m.mounted C S
  have rows : sharpEMWordRows V x γ σ σ L L i a W W g Fixed Key Words Z A Y :=
    ⟨pair,lim _ ja,wa,zw,zw,⟨gz,m⟩,⟨_,_,_,f.2,m.mounted,ls⟩,_,_,_,f.2,m.mounted,ls⟩
  have point := sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,rows⟩
  refine ⟨σ,L,i,a,W,g,Fixed,Key,Words,Z,A,Y,ji,ja,incr _ _ two end' (emCompiler_sharp_tag_natural V 2),
    rows,fun n nw nt => ?_,fun r hr => ?_,bound _ _ _ _ i point ki⟩
  · rw [keep _ nw nt]
    exact (step _ (liftN _ nw)).1
  · have pr := sharp_actual_em_word_point_left hr
    obtain ⟨_,_,orr,gr⟩ := sharp_actual_em_point_above pr
    exact ⟨orr,gr,sharp_actual_em_point_limit (sharp_actual_em_word_point_left point) pr (lim _ ji)⟩

/-- For bounded x the candidate address really is for x. The remaining
two tests are stated as an equivalence, without claiming compatibility. -/
theorem sharp_actual_em_bounded_input (mark : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β)
    (bx : sharpEMBoundedMark V x) :
    ∃ γ σ L, let w := sharpEMWordWitness V γ σ σ L L
      let P := sharpEMWordPoint V x w
      V.Ordinal γ ∧ V.sub x γ ∧ V.sub β γ ∧
      (∃ i a W g Fixed Key Words Z A Y, J i ∧ J a ∧ V.mem i a ∧ P i ∧
        sharpEMWordRows V x γ σ σ L L i a W W g Fixed Key Words Z A Y ∧
        ∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) → J (V.app g n)) ∧
      (∀ r, P r → V.Ordinal r ∧ V.mem γ r ∧ ¬ ∃ z, V.mem z r ∧ r = V.succ z) ∧
      longBlocks V P ∧
      (sharpEMValidator.holds V.mem (push x (V.env w)) ↔ sharpEMCompatibility V x P) := by
  obtain ⟨γ,og,bg,bb,sub,_⟩ := sharp_actual_em_marked_bound mark.addresses.ord mark.bounded hx
  have high := sharp_actual_em_raise_tail tail og
  have limits (i : V.obj) (h : J i ∧ V.mem γ i) :=
    sharp_actual_em_forcing_tail_limit bg high h
  obtain ⟨σ,L,i,a,W,g,Fixed,Key,Words,Z,A,Y,ji,ja,ia,rows,moving,lim,blocks⟩ :=
    sharp_actual_em_direct_mark og (sub bx) high.ord limits high.blocks
  have point := sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,rows⟩
  exact ⟨γ,σ,L,og,sub bx,bb,⟨i,a,W,g,Fixed,Key,Words,Z,A,Y,ji.1,ja.1,ia,point,rows,
    fun n nw nt => (moving n nw nt).1⟩,lim,blocks,(sharp_actual_em_validator_bounded bx).trans
      ⟨fun r => r.2.2,fun h => ⟨⟨γ,og,sub bx,lim⟩,blocks,h⟩⟩⟩
end IU13B2.Dyadic.InternalTree.Loom
