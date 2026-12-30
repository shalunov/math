import IU13BMountWitnessSpelling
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

def WideRank (N : ZFCModel.{0}) (U t A : N.obj) :=
  ScopedRank N U t A ∧
    ∃ i, N.mem i U ∧ ∃ j, N.mem j U ∧ ∃ k, N.mem k U ∧ ∃ l, N.mem l U ∧
      i = N.succ t ∧ j = N.succ i ∧ k = N.succ j ∧ l = N.succ k ∧ N.Ordinal l

theorem wide_code (t A : Nat) :
    Scope.codesIn (fun N U r => WideRank N U (r t) (r A)) :=
  changeCode (ciAnd (ScopedRank_code t A) (ciSome (ciSome (ciSome (ciSome
    (ciAnd (next_code (t+4) 3) (ciAnd (next_code 3 2) (ciAnd (next_code 2 1)
      (ciAnd (next_code 1 0) (ordinal_code 0)))))))))) (fun _ _ _ => Iff.rfl)

theorem wide_iff (o : M.Ordinal θ) (lev : levels M θ Tower)
    (bt : M.mem β (M.succ θ)) :
    WideRank M (M.app Tower β) t A ↔
      M.mem (nativeRankFour M t) β ∧ A = M.app Tower t := by
  have ob := ordinal_le o bt
  have tr := lev.trans o bt
  have get (tb : M.mem (nativeRankFour M t) β) := native_small_actual_rank_witness o lev
    (below_top (below_le o bt tb)) (lev.mono o bt tb)
  have top (tb : M.mem (nativeRankFour M t) β) : M.mem t β :=
    ob.1 _ tb _ (below_top (below_top (below_top (at_top _ _))))
  constructor
  · rintro ⟨⟨H,_,test,x⟩,_,_,_,_,_,_,_,lu,rfl,rfl,rfl,rfl,lo⟩
    have tb := Rule5.ordinal_in_actual_rank o lev bt lo lu
    obtain ⟨_,r,_,au,_,yu,rm,eq⟩ := get tb
    have id := native_scoped_levels_identifies tr au (ord_mem ob (top tb)) r rm yu test _ (at_top _ _)
    obtain ⟨_,_,_,_,_,hm,_⟩ := test
    exact ⟨tb,(map_at hm x).symm.trans (id.trans eq)⟩
  rintro ⟨tb,rfl⟩
  obtain ⟨H,r,hu,_,su,yu,hm,eq⟩ := get tb
  have a := lev.ordinals o bt
  refine ⟨⟨H,hu,native_scoped_levels_realizes tr su yu hm (ord_mem ob (top tb)) r,?_⟩,
    _,su,_,a _ (ob.1 _ tb _ (below_top (at_top _ _))),_,a _ (ob.1 _ tb _ (at_top _ _)),
    _,a _ tb,rfl,rfl,rfl,rfl,ord_mem ob tb⟩
  exact eq ▸ (hm.2 _ (at_top _ _)).2

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
