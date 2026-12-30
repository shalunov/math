import SharpActualEMWordRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ σ τ i a W U g Fixed Key Words Z α Y L R : V.obj} {J : V.obj → Prop}

def sharpEMWordWitness (V : ZFCModel.{0}) (γ σ τ L R : V.obj) :=
  V.ordered γ (V.ordered (V.ordered σ τ) (V.ordered L R))

theorem sharp_actual_em_word_blocks_bound (V : ZFCModel.{0}) (B γ : V.obj) :
    ∃ k, V.Ordinal k ∧ ∀ σ τ L R i,
      sharpEMWordPoint V B (sharpEMWordWitness V γ σ τ L R) i → V.mem k i →
      longBlocks V (sharpEMWordPoint V B (sharpEMWordWitness V γ σ τ L R)) := by
  obtain ⟨P,pp⟩ := sharp_actual_em_paired_pool V
  obtain ⟨Q,wp⟩ := sharp_actual_em_word_pool V B γ
  obtain ⟨T,tt⟩ := V.cartesian Q Q
  obtain ⟨D,dt⟩ := V.cartesian P T
  let H (d i : V.obj) := sharpEMWordPoint V B (V.ordered γ d) i
  have pd : ∃ (φ : Formula) (s : Nat → V.obj), ∀ d i, φ.holds V.mem (push i (push d s)) ↔ H d i := by
    have f : sharpEMUniform (fun M r =>
        ∃ w, w = M.ordered (r 3) (r 1) ∧ sharpEMWordPoint M (r 2) w (r 0)) := by
      apply sharpEMUniform.some
      exact (sharpEMUniform.orderedEq 0 4 2).both (sharp_actual_em_uniform_word_point 3 0 1)
    obtain ⟨φ,sat⟩ := f
    refine ⟨φ,push B (V.env γ),fun d i =>
      (sat V (push i (push d (push B (V.env γ))))).trans ?_⟩
    exact ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩
  obtain ⟨k,ok,unb⟩ := sharp_actual_em_pigeonhole_bound D pd
  refine ⟨k,ok,fun σ τ L R i pi ki => ?_⟩
  have ord (j : V.obj) (h : sharpEMWordPoint V B (sharpEMWordWitness V γ σ τ L R) j) :=
    (sharp_actual_em_point_above (sharp_actual_em_word_point_left h)).2.2.1
  have small : V.mem (V.ordered (V.ordered σ τ) (V.ordered L R)) D := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pair,_,_,_,_,⟨_,m⟩,⟨_,_,_,f,_,l⟩,_,_,_,t,_,r⟩ :=
      sharp_actual_em_word_rows_iff.mp pi
    have p := pp _ _ _ _ (sharp_actual_em_paired_rows_iff.mpr ⟨_,_,_,_,pair⟩)
    have q := (tt (V.ordered L R)).mpr ⟨_,_,wp _ _ _ _ _ _ _ _ _ _ _ _ m f l,
      wp _ _ _ _ _ _ _ _ _ _ _ _ m t r,rfl⟩
    exact (dt _).mpr ⟨_,_,p,q,rfl⟩
  refine sharp_actual_em_unbounded_blocks_two B (sharpEMWordWitness V γ σ τ L R)
    (P := sharpEMWordPoint V) ?_ (fun _ => Iff.rfl) ord
    (unb _ i small pi (ord _ pi) ki)
  intro b w j
  obtain ⟨φ,sat⟩ := sharp_actual_em_uniform_word_point b w j
  exact ⟨φ,sat V⟩

/-- One pair of full diagrams, read on one actual block and realized
on a definable class containing blocks of every ordinal length. -/
theorem sharp_actual_em_cofinal_word_rows (og : V.Ordinal γ) (bg : V.sub B γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ) :
    ∃ σ τ L R j i a W U g Fixed Key Words Z α Y, J j ∧ J i ∧ J a ∧ V.mem j i ∧
      imageCut V (sharpLiteralConstructible V B) (fun z => z = B) a U ∧
      sharpEMWordRows V B γ σ τ L R i a W U g Fixed Key Words Z α Y ∧
      (∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) → J (V.app g n) ∧ ¬ V.mem (V.app g n) j) ∧
      (∀ r, sharpEMPoint V B (V.ordered γ σ) r →
        V.Ordinal r ∧ V.mem γ r ∧ ¬ ∃ z, V.mem z r ∧ r = V.succ z) ∧
      longBlocks V (sharpEMWordPoint V B (sharpEMWordWitness V γ σ τ L R)) := by
  obtain ⟨k,ok,bound⟩ := sharp_actual_em_word_blocks_bound V B γ
  have large : ∃ h, V.Ordinal h ∧ (k = h ∨ V.mem k h) ∧ (V.omega = h ∨ V.mem V.omega h) := by
    rcases sharp_actual_em_receiver_compare ok V.omega_ord with eq|lt|gt
    · exact ⟨k,ok,.inl rfl,.inl eq.symm⟩
    · exact ⟨V.omega,V.omega_ord,.inr lt,.inl rfl⟩
    · exact ⟨k,ok,.inl rfl,.inr gt⟩
  obtain ⟨h,oh,kh,wh⟩ := large
  obtain ⟨j,a,U,C,E,S,g,τ,i,hj,ji,ji',assn,moving,jj,ja,jlt,cut,frame,_,ty,_⟩ :=
    sharp_actual_em_forcing_type_above og tail h oh
  obtain ⟨W,σ,pair⟩ := sharp_actual_em_paired_original og bg (tail.ord _ ja).1
    (tail.ord _ ja).2 cut frame assn ty
  have small (z : V.obj) (e : z = h ∨ V.mem z h) : V.mem z j :=
    e.elim (fun eq => eq.symm ▸ hj) ((tail.ord _ jj).1.1 _ hj _)
  have wa := (tail.ord _ ja).1.1 _ jlt _ (small _ wh)
  obtain ⟨L,R,Fixed,Key,Words,Z,α,Y,rows⟩ :=
    sharp_actual_em_word_rows pair (sharp_actual_em_forcing_tail_limit bg tail ja) wa
  have pi := sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,rows⟩
  have blocks := bound _ _ _ _ _ pi ((tail.ord _ ji).1.1 _ ji' _ (small _ kh))
  refine ⟨σ,τ,L,R,j,i,a,W,U,g,Fixed,Key,Words,Z,α,Y,jj,ji,ja,ji',cut,rows,moving,?_,blocks⟩
  intro r hr
  obtain ⟨_,_,orr,gr⟩ := sharp_actual_em_point_above hr
  exact ⟨orr,gr,sharp_actual_em_point_limit (sharp_actual_em_word_point_left pi) hr
    (sharp_actual_em_forcing_tail_limit bg tail ji)⟩
end IU13B2.Dyadic.InternalTree.Loom
