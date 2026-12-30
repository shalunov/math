import IU13BMountWitnessStable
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

variable {μ Γ ν : M.obj}

theorem wide_match (reg : M.Cofinality θ θ) (wt : M.mem M.omega θ)
    (small : M.mem μ θ) (number : M.Map d (M.power D) μ) (inj : M.InjOn d (M.power D))
    (desc : Descriptions M S Γ C D) (start : M.mem ν θ) (T₀ S₀ : M.obj) :
    ∃ l h, M.mem ν l ∧ M.mem l θ ∧ M.mem (nativeRankFour M (M.succ (triple M l))) h ∧
      M.mem h θ ∧ AgreesAt M S Γ C T₀ S₀ l h := by
  obtain ⟨F,m,col⟩ := profiles M θ T₀ S₀ D
  obtain ⟨z,_,again⟩ := unbounded_value reg wt small number inj m
  obtain ⟨l,lt,vl,fl⟩ := again _ start
  have step := regular_limit reg wt
  have up4 {x} (xt : M.mem x θ) : M.mem (nativeRankFour M x) θ :=
    step _ (step _ (step _ (step _ xt)))
  obtain ⟨h,ht,lh,fh⟩ := again _ (up4 (up4 lt))
  have eq := (map_at m fl).trans (map_at m fh).symm
  refine ⟨l,h,vl,lt,lh,ht,?_⟩
  intro T k v E B tree kw vm ca ba
  have ds := desc _ _ _ _ _ tree kw vm ca ba
  have a := col l (description M T k v E B) lt
  have b := col h (description M T k v E B) ht
  rw [eq] at a
  exact profile_iff.symm.trans ((and_iff_right ds).symm.trans
    (a.symm.trans (b.trans ((and_iff_right ds).trans profile_iff))))

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
