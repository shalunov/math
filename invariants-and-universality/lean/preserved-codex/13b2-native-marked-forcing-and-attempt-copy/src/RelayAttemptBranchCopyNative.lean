import RelayAttemptBranchTotalNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_attempt_branch_copy {O E J π Q R μ S U L A : M.obj}
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map S M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app S (M.succ n)) (M.app S n))
    (lm : M.Map L M.omega U) (em : ∀ i, M.mem i M.omega →
      ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i) ∧ M.Onto e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (ac : ∀ i, M.mem i M.omega → M.sub (M.app L i) A) :
    ∃ P C G, M.Map P M.omega M.omega ∧ M.app P M.empty = M.empty ∧
      (∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l)) ∧
      M.Map G M.omega C ∧
      (∀ k, M.mem k M.omega →
        AttemptAtomic M (M.app G k) (M.app L (M.app P k)) Q) ∧
      (∀ k l, M.mem l M.omega → M.mem k l → ∀ f x y,
        M.atPair J (M.ordered (M.app P k) (M.app P l)) f → M.atPair f x y →
        M.mem x (M.app L (M.app P k)) → M.mem y (M.app L (M.app P l)) →
        M.app (M.app G k) x = M.app (M.app G l) y) ∧
      M.sub (M.app G M.empty) π := by
  obtain ⟨P,pm,base,legal,pr⟩ := actual_attempt_branch_path r m sm b
  have total := actual_attempt_copy_total r m sm b lm em ef pr
  obtain ⟨atomic,compat,root⟩ := actual_attempt_copy_reads r m sm b
  have region {i x y : M.obj} (iw : M.mem i M.omega) (h : AttemptCopyRead M S i x y) :
      M.mem x (M.app L i) ∧ M.mem y Q := by
    obtain ⟨k,X,n,p,g,σ,kx,sh,rs,xy⟩ := h
    have rows := actual_attempt_shape_rows (r _ (pair_domain sm kx).2) sh
    obtain ⟨e,D,ee,dd,atom,_⟩ := rows.2.2.1 _ _ rs
    obtain ⟨e',ei,ep,_⟩ := em _ iw
    obtain rfl := ef _ _ _ ee ei
    obtain ⟨xd,yq⟩ := pair_domain atom.map xy
    obtain ⟨ℓ,_,ex⟩ := (dd _).mp xd
    exact ⟨(pair_domain ep ex).2,yq⟩
  obtain ⟨D,dd⟩ := M.cartesian A Q
  let C := M.power D
  have row (k i : M.obj) (kp : M.atPair P k i) :
      ∃ g, M.mem g C ∧ ∀ x y, M.atPair g x y ↔ AttemptCopyRead M S i x y := by
    have iw := (pair_domain pm kp).2
    obtain ⟨g,gg⟩ := M.relate (M.app L i) Q (push S (M.env i))
      (fun q => AttemptCopyRead M (q 2) (q 3) (q 0) (q 1))
      (by unfold AttemptCopyRead AttemptShape; sets16410)
    change M.Rel (M.app L i) Q g (AttemptCopyRead M S i) at gg
    refine ⟨g,(M.laws.power_spec _ _).mpr ?_,?_⟩
    · intro z zg
      obtain ⟨x,y,xl,yq,rfl⟩ := gg.1 _ zg
      exact (dd _).mpr ⟨x,y,ac _ iw _ xl,yq,rfl⟩
    · intro x y
      constructor
      · intro xy
        obtain ⟨a,b,al,bq,eq⟩ := gg.1 _ xy
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
        exact (gg.2 _ _ al bq).mp xy
      · intro h
        obtain ⟨xl,yq⟩ := region iw h
        exact (gg.2 _ _ xl yq).mpr h
  obtain ⟨G,gg⟩ := M.relate M.omega C (push P (M.env S))
    (fun q => ∃ i, M.atPair (q 2) (q 0) i ∧
      ∀ x y, M.atPair (q 1) x y ↔ AttemptCopyRead M (q 3) i x y)
    (by unfold AttemptCopyRead AttemptShape; sets16410)
  change M.Rel M.omega C G (fun k f => ∃ i, M.atPair P k i ∧
    ∀ x y, M.atPair f x y ↔ AttemptCopyRead M S i x y) at gg
  obtain ⟨gm,gr⟩ := gg.map (by
    intro k kw
    obtain ⟨f,fc,fr⟩ := row _ _ (pm.2 _ kw).2
    refine ⟨f,fc,⟨_,(pm.2 _ kw).2,fr⟩,?_⟩
    rintro g gc ⟨j,jk,js⟩
    rw [← map_at pm jk] at js
    exact M.laws.ext _ _ (fun z => by
      constructor
      · intro zg
        obtain ⟨x,y,_,_,rfl⟩ := (dd _).mp ((M.laws.power_spec _ _).mp gc _ zg)
        exact (fr _ _).mpr ((js _ _).mp zg)
      · intro zf
        obtain ⟨x,y,_,_,rfl⟩ := (dd _).mp ((M.laws.power_spec _ _).mp fc _ zf)
        exact (js _ _).mpr ((fr _ _).mp zf)))
  have reads k (kw : M.mem k M.omega) x y :
      M.atPair (M.app G k) x y ↔ AttemptCopyRead M S (M.app P k) x y := by
    obtain ⟨i,pi,rs⟩ := gr _ kw
    rw [← map_at pm pi] at rs
    exact rs x y
  have Arow k (kw : M.mem k M.omega) : AttemptAtomic M (M.app G k) (M.app L (M.app P k)) Q := by
    have iw := (pm.2 _ kw).1
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro z zg
      obtain ⟨x,y,_,_,rfl⟩ := (dd _).mp ((M.laws.power_spec _ _).mp (gm.2 _ kw).1 _ zg)
      obtain ⟨xl,yq⟩ := region iw ((reads _ kw _ _).mp zg)
      exact ⟨x,y,xl,yq,rfl⟩
    · intro x xl
      obtain ⟨y,yq,h⟩ := total _ _ _ (pm.2 _ kw).2 xl
      refine ⟨y,yq,(reads _ kw _ _).mpr h,?_⟩
      intro z pz
      exact (atomic _ _ _ _ _ ((reads _ kw _ _).mp pz) h).1.mp rfl
    · intro x y u v xu yv
      exact atomic _ _ _ _ _ ((reads _ kw _ _).mp xu) ((reads _ kw _ _).mp yv)
  refine ⟨P,C,G,pm,base,legal,gm,Arow,?_,?_⟩
  · intro k l lw kl f x y jf xy xl yl
    have kw := M.omega_ord.1 _ lw _ kl
    exact compat _ _ _ _ _ _ _ _ (legal _ _ lw kl) rfl jf xy
      ((reads _ kw _ _).mp ((Arow _ kw).1.map.2 _ xl).2)
      ((reads _ lw _ _).mp ((Arow _ lw).1.map.2 _ yl).2)
  · intro z zg
    have ew := M.laws.infinity.1.1
    obtain ⟨x,y,_,_,rfl⟩ := (Arow _ ew).1.1 _ zg
    have h := (reads _ ew _ _).mp zg
    exact root _ _ (base ▸ h)

end IU13B2.Dyadic.InternalTree.Loom
