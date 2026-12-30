import SharpActualEMSilverJoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {r : V.obj}

/-- The names on any of the allowed tapes lie in the power set of r.
One alphabet therefore suffices for the complete diagrams of all marks. -/
theorem sharp_actual_em_gap_sections (orr : V.Ordinal r) :
    ∃ D, ∀ A γ g Fixed Key Words Z α Y U C E S T,
      V.sub A r → V.mem γ r →
      SharpEMMount V V.omega g γ A Fixed Key Words Z α Y →
      sharpEMTicketFrame V A U C E S →
      sharpEMWordSection V C Words S α T → V.mem T D := by
  obtain ⟨P,C₀,_,prod,_,codes,_,_⟩ :=
    sharp_grammar_decoder V V.omega (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨F,K,names,key⟩ := sharp_actual_em_alphabet V V.omega (V.power r) r
  obtain ⟨W,words⟩ := V.map_space V.omega K
  obtain ⟨X,cart⟩ := V.cartesian C₀ W
  refine ⟨V.power X,?_⟩
  rintro A γ g Fixed Key Words Z α Y U C E S T ar gr m ⟨J,Q,syn,_,rfl,_,_⟩ theory
  have eq : Q = P := V.laws.ext _ _ fun z => (syn.1 z).trans (prod z).symm
  subst Q
  have cs : J.C = C₀ := V.laws.ext _ _ fun c => (syn.2.1 c).trans (codes c).symm
  have fs : V.sub Fixed F := by
    intro x xf
    apply (names _).mpr
    apply Or.inl
    apply (V.laws.power_spec _ _).mpr
    rcases (m.names _).mp xf with xg|rfl
    · have xr : V.mem x r := ((V.mem_succ _ _).mp xg).elim (orr.1 _ gr x)
        (fun h => h.symm ▸ gr)
      exact orr.1 _ xr
    · exact ar
  have ks : V.sub Key K := by
    intro z zk
    apply (key _).mpr
    rcases (m.key _).mp zk with mov|⟨x,xf,e⟩
    · exact .inl mov
    · exact .inr ⟨x,fs _ xf,e⟩
  apply (V.laws.power_spec _ _).mpr
  intro t ht
  obtain ⟨c,w,cc,ww,rfl⟩ := theory.1 _ ht
  exact (cart _).mpr ⟨c,w,cs ▸ cc,(words _).mpr
    (sharp_em_map_widen ((m.words _).mp ww) ks),rfl⟩

/-- Pool both the mark and the complete word witness, independently of
the stage of occurrence. -/
theorem sharp_actual_em_gap_pool (orr : V.Ordinal r) :
    ∃ D, ∀ A γ σ τ L R i, V.sub A r → V.mem γ r →
      sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L R) i →
      V.mem (V.ordered A (sharpEMWordWitness V γ σ τ L R)) D := by
  obtain ⟨P,pp⟩ := sharp_actual_em_paired_pool V
  obtain ⟨Q,wp⟩ := sharp_actual_em_gap_sections orr
  obtain ⟨T,tt⟩ := V.cartesian Q Q
  obtain ⟨H,ht⟩ := V.cartesian P T
  obtain ⟨W,wt⟩ := V.cartesian r H
  obtain ⟨D,dt⟩ := V.cartesian (V.power r) W
  refine ⟨D,fun A γ σ τ L R i ar gr pi => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pair,_,_,_,_,⟨_,m⟩,⟨_,_,_,f,_,l⟩,_,_,_,t,_,u⟩ :=
    sharp_actual_em_word_rows_iff.mp pi
  have p := pp _ _ _ _ (sharp_actual_em_paired_rows_iff.mpr ⟨_,_,_,_,pair⟩)
  have q := (tt (V.ordered L R)).mpr
    ⟨_,_,wp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ar gr m f l,
      wp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ar gr m t u,rfl⟩
  have h := (ht (V.ordered (V.ordered σ τ) (V.ordered L R))).mpr ⟨_,_,p,q,rfl⟩
  have w := (wt (sharpEMWordWitness V γ σ τ L R)).mpr ⟨_,_,gr,h,rfl⟩
  exact (dt _).mpr ⟨_,_,(V.laws.power_spec _ _).mpr ar,w,rfl⟩

/-- For each pooled pair, the assertion of no occurrence between r and i
cannot persist cofinally once the pair occurs above r. -/
theorem sharp_actual_em_gap (orr : V.Ordinal r) :
    ∃ h, V.Ordinal h ∧ V.mem r h ∧ ∀ A γ σ τ L R,
      V.sub A r → V.mem γ r →
      (∃ i, V.mem r i ∧ sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L R) i) →
      ∃ i, V.mem r i ∧ V.mem i h ∧
        sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L R) i := by
  obtain ⟨D,pool⟩ := sharp_actual_em_gap_pool orr
  let P (d i : V.obj) := ¬∃ A w j, d = V.ordered A w ∧ V.mem r j ∧ V.mem j i ∧
    sharpEMWordPoint V A w j
  have pd : ∃ (φ : Formula) (s : Nat → V.obj), ∀ d i,
      φ.holds V.mem (push i (push d s)) ↔ P d i := by
    have f : sharpEMUniform (fun M s => ¬∃ A w j, s 1 = M.ordered A w ∧
        M.mem (s 2) j ∧ M.mem j (s 0) ∧ sharpEMWordPoint M A w j) := by
      apply sharpEMUniform.neg
      apply sharpEMUniform.some
      apply sharpEMUniform.some
      apply sharpEMUniform.some
      exact (sharpEMUniform.orderedEq 4 2 1).both ((sharpEMUniform.atom 5 0).both
        ((sharpEMUniform.atom 0 3).both (sharp_actual_em_uniform_word_point 2 1 0)))
    obtain ⟨φ,sat⟩ := f
    exact ⟨φ,V.env r,fun d i => sat V (push i (push d (V.env r)))⟩
  obtain ⟨k,ok,late⟩ := sharp_actual_em_pigeonhole_bound D pd
  have large : ∃ h, V.Ordinal h ∧ V.mem r h ∧ V.mem k h := by
    rcases sharp_actual_em_receiver_compare orr ok with e|rk|kr
    · subst k
      exact ⟨V.succ r,sharp_em_succ_ordinal orr,(V.mem_succ _ _).mpr (.inr rfl),
        (V.mem_succ _ _).mpr (.inr rfl)⟩
    · exact ⟨V.succ k,sharp_em_succ_ordinal ok,(V.mem_succ _ _).mpr (.inl rk),
        (V.mem_succ _ _).mpr (.inr rfl)⟩
    · exact ⟨V.succ r,sharp_em_succ_ordinal orr,(V.mem_succ _ _).mpr (.inr rfl),
        (V.mem_succ _ _).mpr (.inl kr)⟩
  obtain ⟨h,oh,rh,kh⟩ := large
  refine ⟨h,oh,rh,?_⟩
  rintro A γ σ τ L R ar gr ⟨i,ri,pi⟩
  let w := sharpEMWordWitness V γ σ τ L R
  have oi := (sharp_actual_em_point_above (sharp_actual_em_word_point_left pi)).2.2.1
  have small := pool _ _ _ _ _ _ _ ar gr pi
  apply Classical.byContradiction
  intro none
  have clear : P (V.ordered A w) h := by
    rintro ⟨A',w',j,e,rj,jh,pj⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact none ⟨j,rj,jh,pj⟩
  obtain ⟨j,miss,ij⟩ := late _ h small clear oh kh i oi
  exact miss ⟨A,w,i,rfl,ri,ij,pi⟩

end IU13B2.Dyadic.InternalTree.Loom
