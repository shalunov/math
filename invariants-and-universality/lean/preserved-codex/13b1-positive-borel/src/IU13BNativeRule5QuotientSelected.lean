import IU13BNativeRule5QuotientTower

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Same support, tower, old type, and elementary map at every arity.
The evaluation range Z is not asserted to be transitive. In particular,
the ordinal coverage below is weaker than coverage of the whole level. -/
theorem DerivedSignedStrength.quotient
    {δ H Ambient θ τ α Signed L B E : V.obj}
    (st : DerivedSignedStrength V Ambient δ H θ τ α Signed L B E)
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (incl : V.sub (V.app H δ) Ambient)
    (o : V.Ordinal θ) (dθ : V.mem δ θ)
    (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α) :
    ∃ R Y j P Z c I C,
      levels V θ R ∧ V.isTrans Y ∧ Elementary V (V.app R θ) Y j ∧
      V.sub (V.app H α) Y ∧ V.mem P (V.app H δ) ∧
      Scope.ScopedPower V Ambient (V.app H α) (V.app H (V.succ α)) ∧
      QuotientValues V Ambient τ α (V.app H (V.succ α)) E j P Z c ∧
      QuotientComparison V Ambient τ E P c ∧ V.sub α Z ∧
      (∀ b, V.mem b τ → Scope.ConstantValue V Ambient τ P c b b) ∧
      V.mem (V.app j τ) Z ∧ Scope.ConstantValue V Ambient τ P c τ (V.app j τ) ∧
      V.mem τ (V.app j τ) ∧
      V.mem I Ambient ∧ V.mem C Ambient ∧ V.Map E I C ∧ Scope.TowerKeys V Ambient V.omega τ I ∧
      (∀ n, V.mem n V.omega → ∃ D T, V.mem D Ambient ∧ V.mem T Ambient ∧
        Scope.Support V Ambient n τ D ∧ Scope.Support V Ambient n α T ∧
        ∀ B', V.sub B' D →
          V.mem B' (V.app H (V.succ α)) ∧ V.mem B' Ambient ∧ V.mem (V.ordered n B') Ambient ∧
          V.mem (V.ordered n B') I ∧ V.mem (V.app E (V.ordered n B')) Ambient ∧
          V.atPair E (V.ordered n B') (V.app E (V.ordered n B')) ∧
          V.sub (V.app E (V.ordered n B')) T ∧ V.mem (V.app j B') Z ∧
          Scope.ConstantValue V Ambient τ P c B' (V.app j B') ∧
          ∀ z, V.mem z T → (V.mem z (V.app E (V.ordered n B')) ↔ V.mem z (V.app j B'))) ∧
      ∃ f, V.mem f Ambient ∧ V.Map f τ (V.app H (V.succ α)) ∧
        (∀ b, V.mem b τ → V.atPair f b (V.app B τ)) ∧ V.mem (V.ordered f V.empty) P ∧
        V.atPair c (V.ordered f V.empty) (V.app j (V.app B τ)) ∧
        ∀ i, V.mem i α → V.sub (V.app L i) (V.app H α) ∧
          ∀ p, V.mem p (V.app B i) ↔ V.mem p (V.app L i) ∧
            V.mem p (V.app c (V.ordered f V.empty)) := by
  obtain ⟨R,Y,j,W,N,T,Wr,U,I,r,wa,ty,e,_,kx,fix,jump,cl,_,nr,lr,ir,er,_,_,_,nm,lm,ns,ls,
    tower,_,iu,cu,em,keys,seed,old,proj⟩ := st
  have td := d.1.1.1 _ ad _ ta
  have tx := r.trans o (at_top _ _)
  have inc : V.sub (V.app H δ) (V.app R θ) := by
    rw [← r.agree h o (below_top dθ) (at_top _ _)]
    exact r.sub_top o (below_top dθ)
  have ac : V.mem α (derivedCutoff V α) := below_top (below_top (at_top _ _))
  have cd : V.mem (derivedCutoff V α) δ :=
    inaccessible_succ_mem d (inaccessible_succ_mem d (inaccessible_succ_mem d ad))
  have cθ := o.1 _ dθ _ cd
  have load : V.sub (V.app W α) Y := by
    rw [← r.agree wa o (below_top (o.1 _ dθ _ ad)) (at_top _ _)]
    exact fun _ x => cl _ (r.mono o (below_top cθ) ac _ x)
  have sub : V.sub α (V.app j τ) :=
    fun _ x => e.map_trans ty kx (d.1.1.2.1 _ td) _ jump _ ((ord_mem o cθ).1 _ ac _ x)
  obtain ⟨ar,power⟩ := quotient_successor d h ad Ambient
  obtain ⟨P,Z,c,pr,qv⟩ := quotient_values d h incl td ad ha ar e tx ty inc sub seed
  have two : V.mem V.two V.omega := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have test := qv.comparison d h tr incl td ad ha wa e tx ty inc load (ns _ two) (ls _ two)
    er tower nr nm ar
  have ka : V.sub τ (V.app H (V.succ α)) := fun _ bk =>
    h.ordinals d.1.1 (below_top (inaccessible_succ_mem d ad)) _ (below_top (ha.1.1.1 _ ta _ bk))
  have cover := qv.seed_ordinals d h incl td ar ka e tx ty inc sub seed
  obtain ⟨fixed,moved,crit,gt⟩ := qv.critical_rows d h ta ad fix sub
  obtain ⟨f,fm,cn,pp,hit⟩ := qv.constant _ old
  have fr := rank_map_mem d h (h.ordinals d.1.1 (at_top _ _) _ td) ar fm
  have eq := h.agree wa d.1.1 (below_top ad) (at_top _ _)
  refine ⟨R,Y,j,P,Z,c,I,_,r,ty,e,by rwa [eq],pr,power,qv,test,cover,fixed,moved,crit,gt,
    iu,cu,em,keys,?_,f,incl _ fr,fm,cn,pp,hit,?_⟩
  · intro n nw
    exact ⟨_,_,qv.tower_read d h incl ta ad ha wa ns ls nr lr ir er nm lm tower n nw⟩
  · intro i ia
    rw [eq,map_at qv.map hit]
    exact ⟨(proj _ ia).1,(proj _ ia).2.2.2⟩

end IU13B1.RankClock.Rule5
