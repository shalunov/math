import IU13BNativeRule5DeriveProjection
import IU13BNativeRule5DeriveScoped
import IU13BNativeRule5DeriveMasks

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


abbrev derivedCutoff (V : ZFCModel.{0}) (α : V.obj) := V.succ (V.succ (V.succ α))

/-- Evidence derived from the original strength map. It records the
literal tower construction, its two decoded sections and the image
read on every lower language below α. It does not claim to be the
collapsed short quotient or a coded formula. -/
def DerivedSignedStrength (V : ZFCModel.{0})
    (Ambient δ H θ τ α Signed L B E : V.obj) : Prop :=
  ∃ R Y j A N T Wr U I,
    levels V θ R ∧ levels V α A ∧
    V.isTrans Y ∧ Elementary V (V.app R θ) Y j ∧
    V.mem Signed (V.app R θ) ∧ V.mem τ (V.app R θ) ∧
    (∀ i, V.mem i τ → V.app j i = i) ∧
    V.mem (derivedCutoff V α) (V.app j τ) ∧
    V.sub (V.app R (derivedCutoff V α)) Y ∧
    (∀ x, V.mem x (V.app R (derivedCutoff V α)) →
      (V.mem x Signed ↔ V.mem x (V.app j Signed))) ∧
    V.mem N (V.app H δ) ∧ V.mem T (V.app H δ) ∧ V.mem I (V.app H δ) ∧
    V.mem E (V.app H δ) ∧ V.mem Wr (V.app H δ) ∧ V.mem U (V.app H δ) ∧
    (∀ n, V.mem n V.omega → V.sub (V.app N n) Wr) ∧
    V.Map N V.omega Wr ∧ V.Map T V.omega U ∧
    (∀ n, V.mem n V.omega → SupportStock V n τ (V.app N n)) ∧
    (∀ n, V.mem n V.omega → SupportStock V n α (V.app T n)) ∧
    ActualDerivedTower V N T j I E U ∧
    DerivedTowerSections V Ambient τ α N T j E ∧
    V.mem I Ambient ∧ V.mem (V.power U) Ambient ∧ V.Map E I (V.power U) ∧
    Scope.TowerKeys V Ambient V.omega τ I ∧
    (∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D))) ∧
    V.mem (V.app B τ) (V.app H (V.succ α)) ∧
    ∀ i, V.mem i α →
      V.sub (V.app L i) (V.app A α) ∧
      V.mem (V.app L i) Ambient ∧ V.mem (V.app B i) Ambient ∧
      ∀ p, V.mem p (V.app B i) ↔ V.mem p (V.app L i) ∧ V.mem p (V.app j (V.app B τ))

/-- The support α is supplied by the history selection and is used
unchanged. All witnesses are built from the one instance of strength
at α+3. Neither the outer rank nor θ has to be limit. -/
theorem derive_signed_strength
    {Ambient δ H θ τ W α Signed Raw Names Pack Pool L B S a Truth Cut : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (incl : V.sub (V.app H δ) Ambient)
    (o : V.Ordinal θ) (dθ : V.mem δ θ)
    (td : V.mem τ δ) (w : levels V τ W)
    (ad : V.mem α δ) (ta : V.mem τ α) (ha : Inaccessible V α)
    (cd : V.mem (derivedCutoff V α) δ)
    (st : Strength V δ Signed τ (derivedCutoff V α))
    (raw : V.sub Raw (V.app W τ)) (prod : V.Product Raw Names Pack)
    (names : ∀ m, V.mem m Names → ∃ D, V.sub D V.omega ∧ V.Map m D Pool)
    (lang : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔ V.mem p Pack ∧
      ordinaryFrozenLanguagePair V (V.app H i) i p)
    (types : ∀ i, V.mem i δ → typeTruth V (V.app L i) S a (V.app B i))
    (rows : ∀ p i, V.mem (V.ordered p i) Truth ↔
      V.mem i δ ∧ V.mem p (V.app L i) ∧ V.atPair S p a)
    (tags : FrozenTags V Cut Truth V.empty V.one Signed) :
    ∃ E, V.mem E (V.app H δ) ∧ V.mem E Ambient ∧ ScopedDeltaInside V Ambient δ E ∧
      RankInaccessibleAt V Ambient α ∧ DerivedSignedStrength V Ambient δ H θ τ α Signed L B E := by
  obtain ⟨R,Y,j,r,ty,e,sx,kx,fix,jump,cl,sign⟩ := st _ o dθ
  have tx := r.trans o (at_top _ _)
  have od := d.1.1
  have inc : V.sub (V.app H δ) (V.app R θ) := by
    rw [← r.agree h o (below_top dθ) (at_top _ _)]
    exact r.sub_top o (below_top dθ)
  obtain ⟨A,wa⟩ := h.restrict od ad
  have ac : V.mem α (derivedCutoff V α) := below_top (below_top (at_top _ _))
  have cθ := o.1 _ dθ _ cd
  have lift : V.sub (V.app A α) (V.app R (derivedCutoff V α)) := by
    rw [← r.agree wa o (below_top (o.1 _ dθ _ ad)) (at_top _ _)]
    exact r.mono o (below_top cθ) ac
  have low : V.sub (V.app A α) Y := fun _ x => cl _ (lift _ x)
  have sub : V.sub α (V.app j τ) :=
    fun _ x => e.map_trans ty kx (od.2.1 _ td) _ jump _ ((ord_mem o cθ).1 _ ac _ x)
  have agree (x) (xa : V.mem x (V.app A α)) := sign _ (lift _ xa)
  have fits := derive_registered_packet_bound od h td w ad ta ha wa raw prod names lang
  have projected := derive_signed_projection d h td w ad ta ha wa e tx ty inc sx sub low
    agree lang types rows tags fits
  obtain ⟨N,T,Wr,U,I,E,nr,lr,ir,er,wr,ur,nb,nm,lm,ns,ls,tower⟩ :=
    derive_actual_tower d h e inc td ad
  have sect := derive_tower_sections d h incl td ad ha wa e tx ty inc sub low nr lr er nm lm ns ls tower
  have keys := derive_tower_keys d h tr incl nr nm ns tower
  have lowU : V.sub (V.app A α) Ambient := by
    rw [← h.agree wa od (below_top ad) (at_top _ _)]
    exact fun _ x => incl _ (h.mono od (at_top _ _) ad _ x)
  have one : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  refine ⟨E,er,incl _ er,(native_scoped_delta_inside_iff d h tr incl).mpr er,
    native_rank_inaccessible_true ha wa lowU,
    R,Y,j,A,N,T,Wr,U,I,r,wa,ty,e,sx,kx,fix,jump,cl,sign,nr,lr,ir,er,wr,ur,nb,nm,lm,ns,ls,tower,sect,
    incl _ ir,incl _ (rank_power_mem d h ur),tower.map,keys,?_,?_,?_⟩
  · intro D a ds aa
    exact derive_seed_member_iff d h tr incl td ha wa e tx ty inc sub low (ns _ one)
      (ls _ one) er tower (nm.2 _ one).2 ds aa
  · refine (h.2 _ (below_top (inaccessible_succ_mem d ad)) _).mpr ⟨α,at_top _ _,?_⟩
    rw [h.agree wa od (below_top ad) (at_top _ _)]
    exact fun _ pb => fits _ ta _ (((types _ td) _).mp pb).1
  · intro i ia
    have lr := h.lift_subset wa od ad (fits i ia)
    have br := rank_subset_mem h lr (show V.sub (V.app B i) (V.app L i) from
      fun p pb => ((types _ (od.1 _ ad _ ia) p).mp pb).1)
    exact ⟨fits i ia,incl _ lr,incl _ br,projected i ia⟩

end IU13B1.RankClock.Rule5
