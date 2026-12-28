import RelayAttemptBranchPathNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def AttemptCopyRead (M : ZFCModel.{0}) (S i x y : M.obj) :=
  ∃ k X n p g σ, M.atPair S k X ∧ AttemptShape M X n p g ∧
    M.atPair g i σ ∧ M.atPair σ x y

theorem actual_attempt_shape_rows {O E J π Q X n p g : M.obj}
    (r : ActualAttemptNode M M.omega M.empty O E J π Q X) (sh : AttemptShape M X n p g) :
    (∀ i, (∃ k, M.atPair p k i) ↔ ∃ σ, M.atPair g i σ) ∧
    (∀ i σ τ, M.atPair g i σ → M.atPair g i τ → σ = τ) ∧
    (∀ i σ, M.atPair g i σ →
      ∃ e D, M.atPair E i e ∧ AttemptPrefixDomain M e n D ∧ AttemptAtomic M σ D Q) ∧
    (∀ σ, M.atPair g M.empty σ → M.sub σ π) ∧
    ∀ i j σ τ f x y u v k,
      M.atPair g i σ → M.atPair g j τ → M.atPair O i j → k = M.ordered i j →
      M.atPair J k f → M.atPair f x y → M.atPair σ x u → M.atPair τ y v → u = v := by
  obtain ⟨a,p',g',q,ex,ep,_,_,_,_,_,rows,uniq,_,atoms,root,rest⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := attempt_shape_unique sh ⟨q,ex,ep⟩
  exact ⟨rows,uniq,atoms,root,rest⟩

theorem actual_attempt_copy_common_node {O E J π Q R μ S : M.obj}
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map S M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app S (M.succ n)) (M.app S n))
    {i j x y u v : M.obj} (hx : AttemptCopyRead M S i x u) (hy : AttemptCopyRead M S j y v) :
    ∃ X n p g σ τ, ActualAttemptNode M M.omega M.empty O E J π Q X ∧
      AttemptShape M X n p g ∧ M.atPair g i σ ∧ M.atPair g j τ ∧
      M.atPair σ x u ∧ M.atPair τ y v := by
  have nested := actual_attempt_branch_nested r m sm b
  obtain ⟨k,X,n,p,g,σ,kx,xsh,gσ,sx⟩ := hx
  obtain ⟨l,Y,a,q,f,τ,ly,ysh,fτ,ty⟩ := hy
  rw [← map_at sm kx] at xsh
  rw [← map_at sm ly] at ysh
  have kw := (pair_domain sm kx).1
  have lw := (pair_domain sm ly).1
  have promote {k l n p g a q f i σ x u : M.obj} (lw : M.mem l M.omega)
      (lt : M.mem k l) (sh : AttemptShape M (M.app S k) n p g)
      (sh' : AttemptShape M (M.app S l) a q f)
      (row : M.atPair g i σ) (xy : M.atPair σ x u) :
      ∃ τ, M.atPair f i τ ∧ M.atPair τ x u := by
    have kw := M.omega_ord.1 _ lw _ lt
    have ext := actual_attempt_shape_extends (nested _ lw _ lt) sh' sh
    have rows := actual_attempt_shape_rows (r _ (sm.2 _ kw).1) sh
    have rows' := actual_attempt_shape_rows (r _ (sm.2 _ lw).1) sh'
    obtain ⟨c,ci⟩ := (rows.1 i).mpr ⟨σ,row⟩
    obtain ⟨τ,it⟩ := (rows'.1 i).mp ⟨c,ext.2.1 _ ci⟩
    exact ⟨_,it,ext.2.2 _ _ _ row it _ xy⟩
  rcases M.omega_ord.2.2 _ _ kw lw with eq|lt|gt
  · subst l
    obtain ⟨rfl,rfl,rfl⟩ := attempt_shape_unique xsh ysh
    exact ⟨_,n,p,g,σ,τ,r _ (sm.2 _ kw).1,xsh,gσ,fτ,sx,ty⟩
  · obtain ⟨σ',rσ',x'⟩ := promote lw lt xsh ysh gσ sx
    exact ⟨_,a,q,f,σ',τ,r _ (sm.2 _ lw).1,ysh,rσ',fτ,x',ty⟩
  · obtain ⟨τ',rτ',y'⟩ := promote kw gt ysh xsh fτ ty
    exact ⟨_,n,p,g,σ,τ',r _ (sm.2 _ kw).1,xsh,gσ,rτ',sx,y'⟩

theorem actual_attempt_copy_reads {O E J π Q R μ S : M.obj}
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map S M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app S (M.succ n)) (M.app S n)) :
    (∀ i x y u v, AttemptCopyRead M S i x u → AttemptCopyRead M S i y v →
      (x = y ↔ u = v) ∧ (M.mem x y ↔ M.mem u v)) ∧
    (∀ i j f x y u v k, M.atPair O i j → k = M.ordered i j → M.atPair J k f → M.atPair f x y →
      AttemptCopyRead M S i x u → AttemptCopyRead M S j y v → u = v) ∧
    (∀ x y, AttemptCopyRead M S M.empty x y → M.atPair π x y) := by
  refine ⟨?_,?_,?_⟩
  · intro i x y u v a d
    obtain ⟨X,n,p,g,σ,τ,xr,sh,rs,rt,xu,yv⟩ := actual_attempt_copy_common_node r m sm b a d
    have rows := actual_attempt_shape_rows xr sh
    obtain rfl := rows.2.1 _ _ _ rs rt
    obtain ⟨_,_,_,_,_,read⟩ := rows.2.2.1 _ _ rs
    exact read _ _ _ _ xu yv
  · intro i j f x y u v k ij ek jf xy a d
    obtain ⟨X,n,p,g,σ,τ,xr,sh,rs,rt,xu,yv⟩ := actual_attempt_copy_common_node r m sm b a d
    exact (actual_attempt_shape_rows xr sh).2.2.2.2 _ _ _ _ _ _ _ _ _ _ rs rt ij ek jf xy xu yv
  · rintro x y ⟨k,X,n,p,g,σ,kx,sh,rs,xy⟩
    exact (actual_attempt_shape_rows (r _ (pair_domain sm kx).2) sh).2.2.2.1 _ rs _ xy

end IU13B2.Dyadic.InternalTree.Loom
