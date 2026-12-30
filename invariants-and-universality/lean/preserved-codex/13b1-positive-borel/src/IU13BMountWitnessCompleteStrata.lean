import IU13BMountWitnessStrata
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

theorem room (o : M.Ordinal β) (gap : M.mem (nativeRankFour M (M.succ η)) β) :
    M.mem η β ∧ M.mem (M.succ η) β ∧ M.mem (nativeRankFour M η) β :=
  ⟨o.1 _ gap _ (below_top (below_top (below_top (below_top (at_top _ _))))),
   o.1 _ gap _ (below_top (below_top (below_top (at_top _ _)))),o.1 _ gap _ (at_top _ _)⟩

theorem strata_iff (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β) :
    Strata M (M.app Tower β) δ η i α τ L U S V ↔
      M.mem (nativeRankFour M (M.succ η)) β ∧ M.mem δ η ∧ i = M.succ η ∧
      M.mem α δ ∧ Inaccessible M α ∧ M.mem τ α ∧ L = M.app Tower η ∧
      U = M.app Tower i ∧ S = M.app W α ∧ V = M.app W τ := by
  have o := ordinal_le a₀.ord bt
  have dt := below_top (below_le a₀.ord bt db)
  have inc : M.sub (M.app W δ) (M.app Tower β) := by
    rw [←a₀.lev.agree a₀.stages a₀.ord dt (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt db
  have small (x) (xd : M.mem x δ) : M.mem (nativeRankFour M x) β ∧ M.app W x = M.app Tower x := by
    have lim := fun {y} (hy : M.mem y δ) => Rule5.inaccessible_succ_mem a₀.inc hy
    exact ⟨o.1 _ db _ (lim (lim (lim (lim xd)))),
      (a₀.lev.agree a₀.stages a₀.ord dt (below_top xd)).symm⟩
  unfold Strata
  rw [wide_iff a₀.ord a₀.lev bt,wide_iff a₀.ord a₀.lev bt,wide_iff a₀.ord a₀.lev bt,
    wide_iff a₀.ord a₀.lev bt]
  constructor
  · rintro ⟨_,de,rfl,ad,r,ta,⟨_,l⟩,⟨gap,u⟩,⟨_,s⟩,_,v⟩
    exact ⟨gap,de,rfl,ad,actual_inaccessible a₀.inc a₀.stages (a₀.lev.trans a₀.ord bt) inc ad r,
      ta,l,u,s.trans (small _ ad).2.symm,v.trans (small _ (a₀.inc.1.1.1 _ ad _ ta)).2.symm⟩
  rintro ⟨gap,de,rfl,ad,ina,ta,rfl,rfl,rfl,rfl⟩
  obtain ⟨Z,z⟩ := a₀.stages.restrict a₀.inc.1.1 ad
  have sub : M.sub (M.app Z α) (M.app Tower β) := by
    rw [←a₀.stages.agree z a₀.inc.1.1 (below_top ad) (at_top _ _)]
    exact fun _ h => inc _ (a₀.stages.mono a₀.inc.1.1 (at_top _ _) ad _ h)
  exact ⟨ord_mem o (room o gap).1,de,rfl,ad,Rule5.native_rank_inaccessible_true ina z sub,
    ta,⟨(room o gap).2.2,rfl⟩,⟨gap,rfl⟩,small _ ad,small _ (a₀.inc.1.1.1 _ ad _ ta)⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
