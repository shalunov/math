import IU13BNativeRule5CompileAllTables
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5.Scope.Catalogue
variable {V : ZFCModel.{0}}

/-- The parameter τ occurs as an actual local name in the packet,
and every other local name lies in the permitted language. -/
def NamesRank (V : ZFCModel.{0}) (Base τ p : V.obj) :=
  ∃ c Nm, p = V.ordered c Nm ∧
    (∀ j x, V.atPair Nm j x → V.mem x Base ∨ x = τ) ∧ ∃ j, V.atPair Nm j τ

theorem rank_unique {δ H τ σ p : V.obj}
    (od : V.Ordinal δ) (lev : levels V δ H)
    (td : V.mem τ δ) (sd : V.mem σ δ)
    (a : NamesRank V (V.app H τ) τ p) (b : NamesRank V (V.app H σ) σ p) :
    τ = σ := by
  obtain ⟨_,_,e,x,i,u⟩ := a
  obtain ⟨_,_,f,y,j,v⟩ := b
  obtain ⟨_,rfl⟩ := ordered_inj (M := V) (e.symm.trans f)
  rcases x _ _ v with lt|eq
  · rcases y _ _ u with gt|eq
    · have st := ordinal_in_actual_rank od lev (below_top td) (ord_mem od sd) lt
      have ts := ordinal_in_actual_rank od lev (below_top sd) (ord_mem od td) gt
      exact (not_self V τ (od.2.1 _ td _ st _ ts)).elim
    exact eq
  exact eq.symm

/-- The relation is indexed by q. The rank used to interpret a packet
is read from its own frozen names. Qualification ranges over every upper
assignment, independently of which history will later be selected. -/
def Registry (V : ZFCModel.{0}) (δ H Codes Free U S R : V.obj)
    (T : V.obj → V.obj → V.obj → Prop) :=
  ∀ q p, V.atPair R q p ↔
    V.mem q V.omega ∧ V.mem p Codes ∧ Rule5FreeInPrefix V Free p q ∧
    ∃ τ, V.mem τ δ ∧ NamesRank V (V.app H τ) τ p ∧
      ∀ g, V.Map g V.omega U → (V.atPair S p g ↔ T τ q g)

theorem registry {δ H U A : V.obj} (lev : levels V δ H)
    (Codes Free S : V.obj) {T : V.obj → V.obj → V.obj → Prop}
    (tab : Reads V δ U A T) :
    ∃ R, Registry V δ H Codes Free U S R T := by
  obtain ⟨_,hm⟩ := lev.1
  obtain ⟨R,r⟩ := V.relate V.omega Codes
    (push δ (push H (push Free (push V.omega (push U (push S (V.env A)))))))
    (fun s => (∀ i, V.atPair (s 4) (s 1) i → V.mem i (s 0)) ∧
      ∃ τ Base z, V.mem τ (s 2) ∧ V.atPair (s 3) τ Base ∧ z = V.ordered τ (s 0) ∧
        NamesRank V Base τ (s 1) ∧
        ∀ g, V.Map g (s 5) (s 6) → (V.atPair (s 7) (s 1) g ↔ V.atPair (s 8) z g))
    (by unfold NamesRank; sets16410)
  change V.Rel V.omega Codes R (fun q p => Rule5FreeInPrefix V Free p q ∧
    ∃ τ Base z, V.mem τ δ ∧ V.atPair H τ Base ∧ z = V.ordered τ q ∧
      NamesRank V Base τ p ∧
      ∀ g, V.Map g V.omega U → (V.atPair S p g ↔ V.atPair A z g)) at r
  refine ⟨R,fun q p => ⟨?_,?_⟩⟩
  · intro rp
    obtain ⟨_,_,qw,pc,e⟩ := r.1 _ rp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨pf,τ,Base,_,td,hb,rfl,nm,rd⟩ := (r.2 _ _ qw pc).mp rp
    rw [←map_at hm hb] at nm
    exact ⟨qw,pc,pf,τ,td,nm,fun g gm => (rd g gm).trans (tab _ _ _ td qw gm)⟩
  rintro ⟨qw,pc,pf,τ,td,nm,rd⟩
  exact (r.2 _ _ qw pc).mpr ⟨pf,τ,_,_,td,(hm.2 _ (below_top td)).2,rfl,nm,
    fun g gm => (rd g gm).trans (tab _ _ _ td qw gm).symm⟩

variable {δ H Codes Free U S R q τ p : V.obj} {T : V.obj → V.obj → V.obj → Prop}

theorem Registry.read (reg : Registry V δ H Codes Free U S R T)
    (od : V.Ordinal δ) (lev : levels V δ H)
    (td : V.mem τ δ) (nm : NamesRank V (V.app H τ) τ p)
    (rp : V.atPair R q p) {h : V.obj} (hm : V.Map h V.omega U) :
    V.atPair S p h ↔ T τ q h := by
  obtain ⟨_,_,_,σ,sd,sm,r⟩ := (reg _ _).mp rp
  rw [rank_unique od lev td sd nm sm]
  exact r _ hm

theorem Registry.add (reg : Registry V δ H Codes Free U S R T)
    (td : V.mem τ δ) (qw : V.mem q V.omega)
    (pc : V.mem p Codes) (pf : Rule5FreeInPrefix V Free p q)
    (nm : NamesRank V (V.app H τ) τ p)
    (rd : ∀ h, V.Map h V.omega U → (V.atPair S p h ↔ T τ q h)) :
    V.atPair R q p :=
  (reg q p).mpr ⟨qw,pc,pf,τ,td,nm,rd⟩

/-- A single exact section may be taken at any τ when both
directions of the registered-test equivalence are needed. -/
theorem Registry.section_at (reg : Registry V δ H Codes Free U S R T)
    (od : V.Ordinal δ) (lev : levels V δ H) (td : V.mem τ δ) :
    ∃ K, (∀ q p, V.atPair K q p ↔ V.atPair R q p ∧ NamesRank V (V.app H τ) τ p) ∧
      ∀ q p, V.atPair K q p → ∀ h, V.Map h V.omega U → (V.atPair S p h ↔ T τ q h) := by
  obtain ⟨K,k⟩ := V.relate V.omega Codes (push R (push (V.app H τ) (V.env τ)))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∧ NamesRank V (s 3) (s 4) (s 1))
    (by unfold NamesRank; sets16410)
  change V.Rel V.omega Codes K (fun q p => V.atPair R q p ∧ NamesRank V (V.app H τ) τ p) at k
  have get (q p) (e : V.atPair K q p) : V.atPair R q p ∧ NamesRank V (V.app H τ) τ p := by
    obtain ⟨_,_,qw,pc,eq⟩ := k.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact (k.2 _ _ qw pc).mp e
  refine ⟨K,fun q p => ⟨get q p,?_⟩,fun q p e _ hm =>
    reg.read od lev td (get q p e).2 (get q p e).1 hm⟩
  intro h
  obtain ⟨qw,pc,_⟩ := (reg _ _).mp h.1
  exact (k.2 _ _ qw pc).mpr h

end IU13B1.RankClock.Rule5.Scope.Catalogue
