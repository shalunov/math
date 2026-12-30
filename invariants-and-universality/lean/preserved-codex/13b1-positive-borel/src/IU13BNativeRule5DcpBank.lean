import IU13BNativeRule5Root

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- Free indices of a raw formula do not depend on the dictionary.
Put this relation on the full packet stock by separation. -/
theorem packet_free_relation {Raw Names Pack F : V.obj}
    (prod : V.Product Raw Names Pack) :
    ∃ Free, ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i := by
  obtain ⟨Free,rel⟩ := V.relate Pack V.omega (push Raw (push Names (V.env F)))
    (fun s => ∃ c m, V.mem c (s 2) ∧ V.mem m (s 3) ∧ s 0 = V.ordered c m ∧
      V.atPair (s 4) c (s 1)) (by sets16410)
  change V.Rel Pack V.omega Free (fun p i => ∃ c m, V.mem c Raw ∧ V.mem m Names ∧
    p = V.ordered c m ∧ V.atPair F c i) at rel
  refine ⟨Free,?_⟩
  intro c m cr mn i
  have pp := (prod _).mpr ⟨c,m,cr,mn,rfl⟩
  constructor
  · intro hit
    obtain ⟨_,i',_,iw,e⟩ := rel.1 _ hit
    have eq := (ordered_inj (M := V) e).2
    subst i'
    obtain ⟨c',_,_,_,h,f⟩ := (rel.2 _ _ pp iw).mp hit
    exact ⟨iw,(ordered_inj (M := V) h).1.symm ▸ f⟩
  · exact fun ⟨iw,fi⟩ => (rel.2 _ _ pp iw).mpr ⟨c,m,cr,mn,rfl,fi⟩

/-- Restrict raw formulas before signing. This leaves the full dictionary
stock alone, even for unbounded names. The exact Cartesian product is
therefore still available to the original registered-cutoff proof. -/
theorem dcp_packet_product {Raw Names Pack F Free : V.obj}
    (prod : V.Product Raw Names Pack)
    (lift : ∀ c m, V.mem c Raw → V.mem m Names → ∀ i,
      V.atPair Free (V.ordered c m) i ↔ V.mem i V.omega ∧ V.atPair F c i) (q : V.obj) :
    ∃ R P, V.sub R Raw ∧ V.Product R Names P ∧
      ∀ p, V.mem p P ↔ V.mem p Pack ∧ Rule5FreeInPrefix V Free p q := by
  obtain ⟨R,cut⟩ := V.cut Raw (push V.omega (push F (V.env q)))
    (fun s => ∀ i, V.mem i (s 1) → V.atPair (s 2) (s 0) i → V.mem i (s 3)) (by sets16410)
  change ∀ c, V.mem c R ↔ V.mem c Raw ∧ ∀ i, V.mem i V.omega → V.atPair F c i → V.mem i q at cut
  obtain ⟨P,pr⟩ := V.cartesian R Names
  refine ⟨R,P,fun _ x => ((cut _).mp x).1,pr,?_⟩
  intro p
  constructor
  · intro hit
    obtain ⟨c,m,cR,mn,rfl⟩ := (pr _).mp hit
    obtain ⟨cr,free⟩ := (cut c).mp cR
    refine ⟨(prod _).mpr ⟨c,m,cr,mn,rfl⟩,?_⟩
    intro i fi
    obtain ⟨iw,h⟩ := (lift _ _ cr mn i).mp fi
    exact free _ iw h
  · rintro ⟨pp,free⟩
    obtain ⟨c,m,cr,mn,rfl⟩ := (prod _).mp pp
    exact (pr _).mpr ⟨c,m,(cut _).mpr ⟨cr,fun i iw h => free i
      ((lift _ _ cr mn i).mpr ⟨iw,h⟩)⟩,mn,rfl⟩

/-- The signed bank on this restricted product is the dcp bank at
every threshold. Use the same rank/name predicate and satisfaction
assignment on both banks. -/
theorem dcp_bank_rows {δ Pack P Free q L B Lq Bq S h : V.obj}
    {allowed : V.obj → V.obj → Prop}
    (cut : ∀ p, V.mem p P ↔ V.mem p Pack ∧ Rule5FreeInPrefix V Free p q)
    (full : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔ V.mem p Pack ∧ allowed i p)
    (part : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app Lq i) ↔ V.mem p P ∧ allowed i p)
    (truth : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app B i) ↔ V.mem p (V.app L i) ∧ V.atPair S p h)
    (small : ∀ i, V.mem i δ → ∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app Lq i) ∧ V.atPair S p h) :
    ∀ i, V.mem i δ →
      (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p q) ∧
      (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p q) := by
  intro i hi
  have lang (p) : V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p q := by
    rw [part _ hi,cut,full _ hi]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩⟩
  refine ⟨lang,fun p => ?_⟩
  rw [small _ hi,lang,truth _ hi]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩⟩

/-- Identify the selected token's actual shorter payload with the
row that the restricted bank sends through its extender at τ. The
projection at each later index i can therefore use this exact input. -/
theorem dcp_selected_row
    {Tokens δ Codes Dom Arity Payload Free Largest Inside Inacc Stretch Elastic
      u τ q B Bq : V.obj}
    (tables : Rule5DcpTables V Tokens δ Codes Dom Arity Payload Free
      Largest Inside Inacc Stretch Elastic)
    (dm : V.Map Dom Tokens δ) (am : V.Map Arity Tokens V.omega)
    (ut : V.mem u Tokens) (ud : V.atPair Dom u τ)
    (qw : V.mem q V.omega) (ua : V.atPair Arity u (V.succ q))
    (full : ∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧
      Rule5FreeInPrefix V Free p (V.succ q))
    (part : ∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p q) :
    ∃ Short D R A P E z, V.Map D Tokens Short ∧ V.Map R Short δ ∧
      V.Map A Short V.omega ∧ V.Map P Short (V.power Codes) ∧
      (∀ y, V.mem y E ↔ V.mem y Short ∧ Rule5ElasticToken V P A Largest Inside Inacc Stretch y) ∧
      (∀ v, V.mem v Elastic ↔ V.mem v Tokens ∧ ∃ y, V.atPair D v y ∧ V.mem y E) ∧
      V.mem z Short ∧ V.atPair D u z ∧ V.atPair R z τ ∧ V.atPair A z q ∧
      V.atPair P z (V.app Bq τ) ∧
      (V.mem u Elastic ↔ V.mem z E) := by
  obtain ⟨Short,D,R,A,P,E,d,r,a,b,ec,el,read⟩ := tables
  obtain ⟨z,q',T,zs,dz,aq,rz,az,pz,cut⟩ := read _ ut
  have eq := V.succ_inj (pair_domain a az).2 qw ((map_at am aq).symm.trans (map_at am ua))
  subst q'
  have teq : T = V.app Bq τ := by
    apply V.laws.ext
    intro p
    rw [cut,full,part]
    exact ⟨fun ⟨⟨pb,_⟩,pf⟩ => ⟨pb,pf⟩,fun ⟨pb,pf⟩ =>
      ⟨⟨pb,fun i hi => (V.mem_succ _ _).mpr (.inl (pf i hi))⟩,pf⟩⟩
  subst T
  refine ⟨Short,D,R,A,P,E,z,d,r,a,b,ec,el,zs,dz,map_at dm ud ▸ rz,az,pz,?_⟩
  constructor
  · intro he
    obtain ⟨_,y,dy,ye⟩ := (el u).mp he
    exact (show y = z from (map_at d dy).symm.trans (map_at d dz)) ▸ ye
  · exact fun ze => (el u).mpr ⟨ut,z,dz,ze⟩

end IU13B1.RankClock.Rule5
