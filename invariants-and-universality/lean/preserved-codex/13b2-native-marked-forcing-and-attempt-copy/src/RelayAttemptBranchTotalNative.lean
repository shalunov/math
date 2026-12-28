import RelayAttemptBranchRowsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_attempt_copy_total {O E J π Q R μ S U L P : M.obj}
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map S M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app S (M.succ n)) (M.app S n))
    (lm : M.Map L M.omega U) (em : ∀ i, M.mem i M.omega →
      ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i) ∧ M.Onto e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (pr : ∀ i j, M.atPair P i j ↔ AttemptPathRead M S i j) :
    ∀ k i x, M.atPair P k i → M.mem x (M.app L i) →
      ∃ y, M.mem y Q ∧ AttemptCopyRead M S i x y := by
  let _ := lm
  have nested := actual_attempt_branch_nested r m sm b
  have length := actual_attempt_branch_length r m sm b
  intro k i x ki xi
  obtain ⟨n,X,a,p,g,nX,sx,pi⟩ := (pr _ _).mp ki
  have pm := (actual_attempt_shape_maps (r _ (pair_domain sm nX).2) sx).2.2.1
  have iw := (pair_domain pm pi).2
  obtain ⟨e,ire,ev,eo⟩ := em _ iw
  obtain ⟨l,lw,lx⟩ := eo _ xi
  have nw := (pair_domain sm nX).1
  obtain ⟨z,zw,nz,lz⟩ : ∃ z, M.mem z M.omega ∧
      (n = z ∨ M.mem n z) ∧ (l = z ∨ M.mem l z) := by
    rcases M.omega_ord.2.2 _ _ nw lw with eq|lt|gt
    · exact ⟨l,lw,.inl eq,.inl rfl⟩
    · exact ⟨l,lw,.inr lt,.inl rfl⟩
    · exact ⟨n,nw,.inl rfl,.inr gt⟩
  obtain ⟨c,q,f,h,u,v,_,_,_,_,_,_⟩ := r _ (sm.2 _ zw).1
  have sz : AttemptShape M (M.app S z) c q f := ⟨_,u,v⟩
  have zc := length _ zw c ⟨q,f,u.trans (congrArg (M.ordered c) v)⟩
  rw [← map_at sm nX] at sx
  have qi : M.atPair q k i := by
    rcases nz with rfl|lt
    · obtain ⟨_,rfl,_⟩ := attempt_shape_unique sx sz
      exact pi
    · exact (actual_attempt_shape_extends (nested _ zw _ lt) sz sx).2.1 _ pi
  have rows := actual_attempt_shape_rows (r _ (sm.2 _ zw).1) sz
  obtain ⟨σ,rσ⟩ := (rows.1 i).mp ⟨_,qi⟩
  obtain ⟨e',D,ire',d,atom,_⟩ := rows.2.2.1 _ _ rσ
  obtain rfl := ef _ _ _ ire ire'
  have cw := (actual_attempt_shape_maps (r _ (sm.2 _ zw).1) sz).1
  have lc : M.mem l c := lz.elim (fun eq => eq.symm ▸ zc)
    (fun lt => (ord_mem M.omega_ord cw).1 _ zc _ lt)
  have xd := (d _).mpr ⟨l,lc,lx ▸ (ev.2 _ lw).2⟩
  exact ⟨_,(atom.map.2 _ xd).1,z,_,c,q,f,σ,(sm.2 _ zw).2,sz,rσ,(atom.map.2 _ xd).2⟩

end IU13B2.Dyadic.InternalTree.Loom
