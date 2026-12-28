import RelayFactorTargetArgumentNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

private theorem parse_scope {X Y j G ell A C K r n z f : V.obj}
    (gm : ∃ W, V.Map G V.omega W) (km : V.Map K C (V.power X))
    (names : ∀ D, V.mem D C → ∀ f, V.mem f (V.app K D) ↔ V.mem f X ∧ V.Map f D A)
    (fct : FactorRepresentative V C Y j K r) (parse : ParseSeedRep V G ell r n z f) :
    V.mem z Y ∧ V.mem f X ∧ V.Map f (V.app G n) A := by
  obtain ⟨W,g⟩ := gm
  obtain ⟨D,z',f',S,dc,zy,_,ks,fs,eq⟩ := fct
  obtain ⟨E,_,ge,_,rfl,er⟩ := parse
  obtain ⟨l,ef⟩ := ordered_inj (M := V) (eq.symm.trans er)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
  subst f'
  have h := (names _ dc _).mp (map_at km ks ▸ fs)
  exact ⟨zy,h.1,map_at g ge ▸ h.2⟩

private theorem parse_value {X Y j G ell r n z f u : V.obj}
    (e : Elementary V X Y j) (parse : ParseSeedRep V G ell r n z f)
    (val : multiSeedValue V j r u) :
    V.atPair (V.app j f) z u := by
  obtain ⟨D,_,_,_,rfl,eq⟩ := parse
  obtain ⟨E,z',f',_,t,rfl,ev,jf,zu⟩ := val
  obtain ⟨l,ef⟩ := ordered_inj (M := V) (eq.symm.trans ev)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
  subst f'
  exact (map_at e.1 jf).symm ▸ zu

/-- Every actual internal tuple of finite-factor points is itself
the value of one original tuple-valued name at one original finite
seed in the same target. -/
theorem finite_factor_packed_tuple
    {δ W X Y j κ Base ell C I F G A U K R R' Q : V.obj}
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
    (aX : V.mem A X)
    (bound : ∀ n, V.mem n V.omega → ∀ f, V.Map f (V.app G n) A → V.mem f X)
    (km : V.Map K C (V.power X))
    (names : ∀ D, V.mem D C → ∀ f, V.mem f (V.app K D) ↔ V.mem f X ∧ V.Map f D A)
    (r : ∀ t, V.mem t R ↔ FactorRepresentative V C Y j K t)
    (rr : ∀ t, V.mem t R' ↔ V.mem t R ∧ CutoffRepresentative V G ell t)
    (qm : V.Map Q R' U) (onto : ∀ x, V.mem x U ↔ ∃ t, V.mem t R' ∧ V.atPair Q t x)
    (eqv : ∀ t x, V.mem t R' → (V.atPair Q t x ↔ multiSeedValue V j t x))
    (inside : V.sub U (V.app j A))
    (rankNames : ∀ k n, V.mem k V.omega → V.mem n V.omega →
      ∀ N, V.Map N n (V.app K (V.app G k)) → V.mem N X)
    (rankTuples : ∀ n, V.mem n V.omega → ∃ T, V.mem T X ∧
      (∀ t, V.mem t T ↔ V.Map t n A) ∧
      ∀ k, V.mem k V.omega → ∀ P, V.Map P (V.app G k) T → V.mem P X) :
    ∀ n s, V.mem n V.omega → V.Map s n U →
      ∃ k z P T, V.mem k V.omega ∧ V.Map z k ell ∧ V.mem z (V.app j (V.app G k)) ∧
        V.Map P (V.app G k) T ∧ V.mem P X ∧ V.mem s Y ∧ V.atPair (V.app j P) z s := by
  intro n s nn sm
  obtain ⟨Rep,Len,Seeds,Names,repm,lenm,seedm,namem,rows⟩ :=
    internal_factor_arguments sm qm (fun u h => (onto _).mp h) ⟨_,gm⟩
      (fun t ht => ((rr _).mp ht).2)
      (fun t n z f ht p => parse_scope ⟨_,gm⟩ km names ((r _).mp ((rr _).mp ht).1) p)
  have origSeeds (i : V.obj) (hi : V.mem i n) : V.Map (V.app Seeds i) (V.app Len i) ell := by
    obtain ⟨D,b,gd,sp,_,_⟩ := (rows i hi).2.1
    exact supportMap_iff.mp sp
  obtain ⟨k,z,Proj,_,kk,zm,_,prm,proj⟩ := all_internal_finite_seeds_amalgam nn lenm seedm origSeeds
  have zj := allSeeds _ _ kk zm
  have pick b (bn : V.mem b n) :
      ∃ P f, ResampleShape V (V.app G k) (V.app G (V.app Len b)) A
        (V.app Proj b) (V.app Names b) P f ∧
        V.atPair (V.app j f) z (V.app s b) := by
    obtain ⟨atQ,pr,source⟩ := rows b bn
    have image := parse_value e pr ((eqv _ _ (repm.2 _ bn).1).mp atQ)
    obtain ⟨l,t,q,ln,ws,pc,qm,qp⟩ := proj b bn
    have le := map_at lenm ln
    have te := map_at seedm ws
    have qe := map_at prm pc
    subst l t q
    have len := (lenm.2 _ bn).1
    obtain ⟨f,P,_,fm,hits,mP,sh,cf⟩ :=
      resample_same_extender_factor i h e tx ty inc κδ ωκ baseX fix table covers
        (range _ kk) (range _ len) (gm.2 _ kk).1 (gm.2 _ len).1 (roster _ kk)
        (roster _ len) len kk (supportMap_iff.mp qm) zm (origSeeds _ bn) qp zj
        (namem.2 _ bn).1 source aX (bound _ kk) image
    refine ⟨P,f,⟨supportMap_iff.mpr mP,?_,supportMap_iff.mpr fm,cf⟩,hits⟩
    intro x y xy
    exact map_at mP xy ▸ sh _ (pair_domain mP xy).1
  have kC := range _ kk
  have full f : V.mem f (V.app K (V.app G k)) ↔ V.Map f (V.app G k) A :=
    (names _ kC f).trans ⟨And.right,fun q => ⟨bound _ kk _ q,q⟩⟩
  obtain ⟨B,bm,brows⟩ := actual_resampled_name_roster lenm gm prm namem full
    (fun b hb => roster _ (lenm.2 _ hb).1) (by
      intro b hb
      obtain ⟨P,f,p,_⟩ := pick b hb
      exact ⟨P,f,p⟩)
  have actual b (bn : V.mem b n) : V.mem (V.app B b) X ∧ V.Map (V.app B b) (V.app G k) A ∧
      V.atPair (V.app j (V.app B b)) z (V.app s b) := by
    obtain ⟨P,shape⟩ := brows b bn
    obtain ⟨P',f,shape',value⟩ := pick b bn
    have eq := resampleShape_unique (roster _ (lenm.2 _ bn).1) shape' shape
    exact ⟨bound _ kk _ (supportMap_iff.mp shape.2.2.1),
      supportMap_iff.mp shape.2.2.1,eq ▸ value⟩
  obtain ⟨T,Tx,Ts,TB⟩ := rankTuples _ nn
  have κo := ord_mem i.1.1 κδ
  have nκ := κo.1 _ ωκ _ nn
  have nδ := i.1.1.1 _ κδ _ nκ
  have nX := inc _ (h.ordinals i.1.1 (at_top _ _) _ nδ)
  obtain ⟨P,pm,PX,sY,ps⟩ := one_name_for_actual_target_arguments e tx ty nX aX
    (inc _ (gm.2 _ kk).1) Tx (rankNames _ _ kk nn B bm) (fix _ nκ)
    (fun q h => fix _ (κo.1 _ nκ _ h)) sm inside bm actual Ts (TB _ kk) zj
  exact ⟨k,z,P,T,kk,zm,zj,pm,PX,sY,ps⟩

/-- Relational Tarski–Vaught for every actual internal argument tuple. -/
theorem finite_factor_relational_witness_closure
    {δ W X Y j κ Base ell C I F G A U K R R' Q a₀ : V.obj}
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
    (aX : V.mem A X) (nonA : V.mem a₀ A)
    (bound : ∀ n, V.mem n V.omega → ∀ f, V.Map f (V.app G n) A → V.mem f X)
    (km : V.Map K C (V.power X))
    (names : ∀ D, V.mem D C → ∀ f, V.mem f (V.app K D) ↔ V.mem f X ∧ V.Map f D A)
    (r : ∀ t, V.mem t R ↔ FactorRepresentative V C Y j K t)
    (rr : ∀ t, V.mem t R' ↔ V.mem t R ∧ CutoffRepresentative V G ell t)
    (qm : V.Map Q R' U) (onto : ∀ x, V.mem x U ↔ ∃ t, V.mem t R' ∧ V.atPair Q t x)
    (eqv : ∀ t x, V.mem t R' → (V.atPair Q t x ↔ multiSeedValue V j t x))
    (inside : V.sub U (V.app j A))
    (rankNames : ∀ k n, V.mem k V.omega → V.mem n V.omega →
      ∀ N, V.Map N n (V.app K (V.app G k)) → V.mem N X)
    (rankTuples : ∀ n, V.mem n V.omega → ∃ T, V.mem T X ∧
      (∀ t, V.mem t T ↔ V.Map t n A) ∧
      ∀ k, V.mem k V.omega → ∀ P, V.Map P (V.app G k) T → V.mem P X) :
    ∀ n s Z u, V.mem n V.omega → V.Map s n U → V.mem Z X →
      (∀ b a, V.atPair Z b a → V.mem a A) → V.mem u Y →
      V.atPair (V.app j Z) s u → ∃ w, V.mem w U ∧ V.atPair (V.app j Z) s w := by
  intro n s Z u nn sm Zx Zbound uY hit
  have factor := actual_cutoff_range_exact e ty ⟨_,gm⟩ range
    (fun j jj => inc _ (gm.2 _ jj).1) km names allSeeds bound r rr onto eqv
  obtain ⟨k,z,P,T,kk,zm,zj,pm,PX,sY,ps⟩ :=
    finite_factor_packed_tuple i h e tx ty inc κδ ωκ baseX fix table covers gm roster range
      allSeeds aX bound km names r rr qm onto eqv inside rankNames rankTuples n s nn sm
  obtain ⟨H,w,hm,_,_,hw,sw⟩ := packed_relation_witness_on_same_seed e tx ty
    (inc _ (gm.2 _ kk).1) aX PX Zx pm Zbound (bound _ kk) nonA zj sY uY ps hit
  exact ⟨w,(factor _).mpr ⟨k,z,H,kk,zm,hm,hw⟩,sw⟩

end IU13B2.Dyadic.InternalTree.Loom
