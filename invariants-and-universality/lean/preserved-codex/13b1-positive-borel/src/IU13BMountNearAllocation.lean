import IU13BMountNearOrder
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

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
theorem small_iff (a₀ : Materials M δ W θ Tower νL Pool Par)
    (bt : M.mem β (M.succ θ)) (db : M.mem δ β) :
    SmallRanks M (M.app Tower β) δ α τ S V ↔
      M.mem α δ ∧ Inaccessible M α ∧ M.mem τ α ∧ S = M.app W α ∧ V = M.app W τ := by
  have o := ordinal_le a₀.ord bt
  have dt := below_top (below_le a₀.ord bt db)
  have inc : M.sub (M.app W δ) (M.app Tower β) := by
    rw [←a₀.lev.agree a₀.stages a₀.ord dt (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt db
  have small (x) (xd : M.mem x δ) : M.mem (nativeRankFour M x) β ∧ M.app W x = M.app Tower x := by
    have lim := fun {y} (hy : M.mem y δ) => Rule5.inaccessible_succ_mem a₀.inc hy
    exact ⟨o.1 _ db _ (lim (lim (lim (lim xd)))),
      (a₀.lev.agree a₀.stages a₀.ord dt (below_top xd)).symm⟩
  unfold SmallRanks
  rw [wide_iff a₀.ord a₀.lev bt,
    wide_iff a₀.ord a₀.lev bt]
  constructor
  · rintro ⟨ad,r,ta,⟨_,s⟩,_,v⟩
    exact ⟨ad,actual_inaccessible a₀.inc a₀.stages (a₀.lev.trans a₀.ord bt) inc ad r,
      ta,s.trans (small _ ad).2.symm,v.trans (small _ (a₀.inc.1.1.1 _ ad _ ta)).2.symm⟩
  rintro ⟨ad,ina,ta,rfl,rfl⟩
  obtain ⟨Z,z⟩ := a₀.stages.restrict a₀.inc.1.1 ad
  have sub : M.sub (M.app Z α) (M.app Tower β) := by
    rw [←a₀.stages.agree z a₀.inc.1.1 (below_top ad) (at_top _ _)]
    exact fun _ h => inc _ (a₀.stages.mono a₀.inc.1.1 (at_top _ _) ad _ h)
  exact ⟨ad,Rule5.native_rank_inaccessible_true ina z sub,
    ta,small _ ad,small _ (a₀.inc.1.1.1 _ ad _ ta)⟩


namespace Face

def Rows (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName k w A : N.obj) :=
  Split N w (fun d term => Split N term (fun q B =>
    ∃ l, N.mem l Ω ∧ ∃ α, N.mem α δ ∧ ∃ Small, N.mem Small U ∧ ∃ Vt, N.mem Vt U ∧
    l = N.succ k ∧ q = N.succ l ∧ SmallRanks N U δ α d Small Vt ∧
    OrderedBody N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q Small d Vt B A k l))

theorem rows_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName k w A : Nat) :
    Scope.codesIn (fun N U r => Rows N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five)
      (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r k) (r w) (r A)) :=
  Scope.changeCode (split_code w (split_code 0 (Scope.ciBex (Ω+4) (Scope.ciBex (δ+5)
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (next_code (k+8) 3) (Scope.ciAnd (next_code 3 5)
    (Scope.ciAnd (small_code (δ+8) 2 7 1 0)
    (ordered_body_code (δ+8) (Ω+8) (Zero+8) (One+8) (Two+8) (Three+8) (Four+8) (Five+8)
      (Six+8) (Seven+8) (Par+8) (Var+8) (namedδ+8) (Raw+8) (F+8) (EncName+8) 5 1 7 0 4 (A+8) (k+8) 3)))))))))) 
    (fun _ _ _ => Iff.rfl)

end Face

end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
