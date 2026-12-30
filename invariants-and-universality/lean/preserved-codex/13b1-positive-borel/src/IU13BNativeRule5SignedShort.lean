import IU13BNativeRule5QuotientFactor
import IU13BNativeRule5FactorBounded
import IU13BNativeRule5QuotientSignedIso
import IU13BNativeRule5QuotientOmit
import IU13BNativeRule5CollapseShort
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 58000000
set_option maxRecDepth 8000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- The same tower E and one collapsed graph serve every requested
lower row, including its full language cutoff. -/
theorem DerivedSignedStrength.short
    {δ H U θ τ α Signed L B E : V.obj}
    (st : DerivedSignedStrength V U δ H θ τ α Signed L B E)
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans U) (incl : V.sub (V.app H δ) U)
    (o : V.Ordinal θ) (dθ : V.mem δ θ)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α) :
    ∃ P T C, V.mem P (V.app H δ) ∧ V.mem T (V.app H δ) ∧ V.mem C (V.app H δ) ∧
      Scope.ExactShort V U V.omega V.empty V.one V.two τ α E (V.app H α)
        (V.app H (V.succ α)) P T C ∧
      Scope.ShortEmbedding V U V.omega τ (V.app H (V.succ α)) T P C ∧
      V.mem (V.app B τ) (V.app H (V.succ α)) ∧
      ∀ i, V.mem i α → Scope.ScopedShortProjection V U τ P C
        (V.app B τ) (V.app L i) (V.app B i) := by
  obtain ⟨R,Y,j,P,Z,c,I,D,T,G,r,ty,e,load,pr,power,qv,cmp,_,cover,iso,subset,fixed,
    jump,inc,seed,small,moved,crit,gt,iu,du,em,keys,tower,f,fu,fm,cn,pp,hit,proj⟩ :=
    st.quotient_iso d h tr incl o dθ k ta ad ha
  have ar := (quotient_successor d h ad U).1
  have tx := r.trans o (at_top _ _)
  have missing := qv.omit d h incl k ta ad ha e tx ty inc load jump seed iso cover
  have ord := h.ordinals d.1.1 (below_top ad)
  have atA := h.ordinals d.1.1 (below_top (inaccessible_succ_mem d ad))
  have fix (b) (bk : V.mem b τ) : V.app j b = b :=
    ((qv.constants b (atA _ (below_top (ha.1.1.1 _ ta _ bk))) b).mp (small b bk)).symm
  obtain ⟨allTuple,wit⟩ := qv.factor_inputs d h incl k ta ad ha e tx ty inc load jump seed fix
  obtain ⟨J,pre,read⟩ := qv.bounded_elementary d h k ar e tx ty inc fix allTuple wit
  obtain ⟨C,rt,rc,tu,_,collapse,elementary,image,lift,_⟩ :=
    qv.collapse_short cmp d h tr incl ar pr iso pre read
  obtain ⟨Wa,wa⟩ := h.restrict d.1.1 ad
  have eq := h.agree wa d.1.1 (below_top ad) (at_top _ _)
  have preserve (x z) (xa : V.mem x (V.app H α)) (zz : V.mem z Z) :
      V.mem x z ↔ V.mem x (V.app G z) := by
    have cmp' := iso.mem _ _ (cover _ xa) zz
    rw [fixed _ xa] at cmp'
    exact cmp'.symm
  have zk := k.1.1.1 _ k.2.1 _ V.laws.infinity.1.1
  have zu := incl _ (h.ordinals d.1.1 (at_top _ _) _
    (d.1.1.1 _ d.2.1 _ V.laws.infinity.1.1))
  refine ⟨P,T,C,pr,rt,rc,⟨power,ta,collapse,?_,⟨_,(iso.map.2 _ moved).1,lift _ _ crit,
    (preserve _ _ (ord _ ta) moved).mp gt⟩,subset,missing,I,iu,D,du,em,keys,?_⟩,
    elementary,(pair_domain fm (cn _ zk)).2,?_⟩
  · intro b bk
    have lift' := lift _ _ (small _ bk)
    rwa [fixed _ (ord _ (ha.1.1.1 _ ta _ bk))] at lift'
  · intro n nw
    obtain ⟨K,S,ku,su,ks,ss,rows⟩ := tower n nw
    refine ⟨K,ku,S,su,ks,ss,?_⟩
    intro B' _ bs
    obtain ⟨_,_,keyU,key,entryU,entry,sub,cz,ct,readB⟩ := rows B' bs
    refine ⟨_,keyU,_,entryU,_,tr _ tu _ (iso.map.2 _ cz).1,rfl,key,entry,
      sub,lift _ _ ct,?_⟩
    intro z zs
    have za : V.mem z (V.app H α) := by
      rw [eq]
      exact finite_seed_rank ha wa nw ((ss z (tr _ su _ zs)).mp zs)
    exact (readB _ zs).trans (preserve _ _ za cz)
  · intro i ia
    obtain ⟨bounded,row⟩ := proj i ia
    have cy := collapse.2.1.2 _ pp
    refine ⟨f,fu,V.empty,zu,_,pp,rfl,cn,_,tr _ tu _ cy.1,cy.2,
      fun _ p => ((row _).mp p).1,?_⟩
    intro x xl
    rw [row x,and_iff_right xl,image _ pp]
    exact preserve _ _ (bounded _ xl) (qv.map.2 _ pp).1

theorem DerivedSignedStrength.project_all
    {δ H U θ τ α Signed L B E : V.obj}
    (st : DerivedSignedStrength V U δ H θ τ α Signed L B E)
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans U) (incl : V.sub (V.app H δ) U)
    (o : V.Ordinal θ) (dθ : V.mem δ θ)
    (k : Inaccessible V τ) (ta : V.mem τ α) (ad : V.mem α δ) (ha : Inaccessible V α) :
    ∀ i, V.mem i α → Scope.Projected V U V.omega V.empty V.one V.two τ α E (V.app H α)
      (V.app B τ) (V.app L i) (V.app B i) := by
  obtain ⟨P,T,C,pr,rt,rc,short,emb,old,proj⟩ := st.short d h tr incl o dθ k ta ad ha
  exact fun _ ia => ⟨_,incl _ (quotient_successor d h ad U).1,_,incl _ pr,_,incl _ rt,_,incl _ rc,
    short,emb,old,proj _ ia⟩

end IU13B1.RankClock.Rule5
