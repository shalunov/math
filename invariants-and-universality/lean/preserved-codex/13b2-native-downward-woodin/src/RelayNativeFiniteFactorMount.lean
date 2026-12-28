import RelayFactorElementaryNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- One actual bounded finite-support construction in the original
membership model: complete source and cutoff representation sets,
genuine nominal elementary map into their exact factor range, and
an actual internal transitive Mostowski collapse. All arities in the
elementary map are model-internal. Rank bounds on packed stocks and
low point capture are the only mounting inputs, not elementarity. -/
theorem native_finite_factor_mount
    {δ W X Y j κ Base ell C I F G A a₀ : V.obj}
    (i : Inaccessible V δ) (h : levels V δ W) (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (inc : V.sub (V.app W δ) X)
    (κδ : V.mem κ δ) (ωκ : V.mem V.omega κ) (baseX : V.mem Base X)
    (fix : ∀ u, V.mem u κ → V.app j u = u)
    (table : SeedTable V X Y j C I F)
    (covers : ∀ L, V.mem L C → V.mem (V.power L) X)
    (gm : V.Map G V.omega (V.app W δ))
    (roster : ∀ n, V.mem n V.omega → SupportStock V n Base (V.app G n))
    (range : ∀ n, V.mem n V.omega → V.mem (V.app G n) C)
    (allSeeds : ∀ n z, V.mem n V.omega → V.Map z n ell → V.mem z (V.app j (V.app G n)))
    (aX : V.mem A X) (transA : V.isTrans A) (nonA : V.mem a₀ A)
    (bound : ∀ n, V.mem n V.omega → ∀ f, V.Map f (V.app G n) A → V.mem f X)
    (rankNames : ∀ k n S, V.mem k V.omega → V.mem n V.omega →
      (∀ f, V.mem f S ↔ V.Map f (V.app G k) A) → ∀ N, V.Map N n S → V.mem N X)
    (rankTuples : ∀ n, V.mem n V.omega → ∃ T, V.mem T X ∧
      (∀ t, V.mem t T ↔ V.Map t n A) ∧
      ∀ k, V.mem k V.omega → ∀ P, V.Map P (V.app G k) T → V.mem P X)
    (tupleBound : ∀ n C, V.mem n V.omega → codes V n A C → V.mem (V.power C) X)
    (relBound : ∀ n C D k R, V.mem n V.omega → codes V n A C →
      V.Rel C A R (ReplaceRead V n D k) → V.mem R X)
    (capture : ∀ a, V.mem a A → FiniteFactorValue V j G ell A (V.app j a)) :
    ∃ K R R' Q U J T c,
      V.Map K C (V.power X) ∧
      (∀ D, V.mem D C → ∀ f, V.mem f (V.app K D) ↔ V.mem f X ∧ V.Map f D A) ∧
      (∀ t, V.mem t R ↔ FactorRepresentative V C Y j K t) ∧
      (∀ t, V.mem t R' ↔ V.mem t R ∧ CutoffRepresentative V G ell t) ∧
      V.Map Q R' U ∧
      (∀ u, V.mem u U ↔ ∃ t, V.mem t R' ∧ V.atPair Q t u) ∧
      (∀ u, V.mem u U ↔ FiniteFactorValue V j G ell A u) ∧
      Elementary V A U J ∧ (∀ a, V.mem a A → V.app J a = V.app j a) ∧
      V.Map c U T ∧ V.Onto c U T ∧ V.InjOn c U ∧ V.isTrans T ∧
      ∀ x y, V.mem x U → V.mem y U → (V.mem (V.app c x) (V.app c y) ↔ V.mem x y) := by
  obtain ⟨K,km,names⟩ := full_source_function_roster V C X A
  obtain ⟨R,Q₀,U₀,r,Qm,_,_,_,val⟩ := multi_seed_factor_image e tx ty aX covers table km names
  obtain ⟨R',Q,U,rr,qm,inside,onto,eqv⟩ := cutoff_factor_range (G := G) (ell := ell) Qm val
  have factor := actual_cutoff_range_exact e ty ⟨_,gm⟩ range
    (fun j jj => inc _ (gm.2 _ jj).1) km names allSeeds bound r rr onto eqv
  have rNames k n (kk : V.mem k V.omega) (nn : V.mem n V.omega) (N : V.obj)
      (m : V.Map N n (V.app K (V.app G k))) : V.mem N X := by
    have kin := range _ kk
    have comp f : V.mem f (V.app K (V.app G k)) ↔ V.Map f (V.app G k) A :=
      (names _ kin f).trans ⟨And.right,fun q => ⟨bound _ kk _ q,q⟩⟩
    exact rankNames _ _ _ kk nn comp N m
  have allTuples n s (nn : V.mem n V.omega) (sm : V.Map s n U) : V.mem s Y := by
    obtain ⟨k,z,P,T,kk,zm,zj,pm,PX,sY,ps⟩ :=
      finite_factor_packed_tuple i h e tx ty inc κδ ωκ baseX fix table covers gm roster range
        allSeeds aX bound km names r rr qm onto eqv inside rNames rankTuples n s nn sm
    exact sY
  have witness := finite_factor_relational_witness_closure i h e tx ty inc κδ ωκ baseX fix table
    covers gm roster range allSeeds aX nonA bound km names r rr qm onto eqv inside rNames rankTuples
  have natX b (bw : V.mem b V.omega) : V.mem b X := inc _
    (h.ordinals i.1.1 (at_top _ _) _ (i.1.1.1 _ i.2.1 _ bw))
  have fixNat b (bw : V.mem b V.omega) : V.app j b = b :=
    fix _ ((ord_mem i.1.1 κδ).1 _ ωκ _ bw)
  obtain ⟨J,je,jr⟩ := actual_factor_elementary e tx ty aX inside
    (fun a aa => (factor _).mpr (capture _ aa)) natX fixNat tupleBound relBound allTuples witness
  have sep := finite_factor_extensional i h e tx ty inc κδ ωκ baseX fix table covers gm roster
    range allSeeds aX transA nonA bound factor
  obtain ⟨T,c,cm,cto,ci,tr,ce⟩ := collapse_extensional_factor_image sep
  exact ⟨K,R,R',Q,U,J,T,c,km,names,r,rr,qm,onto,factor,je,jr,cm,cto,ci,tr,ce⟩

end IU13B2.Dyadic.InternalTree.Loom
