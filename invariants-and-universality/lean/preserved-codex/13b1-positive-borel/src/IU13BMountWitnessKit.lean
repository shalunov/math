import IU13BMountWitnessInternal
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

def Atlas (a₀ : Materials M δ W θ Tower νL Pool Par) (R : M.obj) :=
  ∀ q p, M.mem q M.omega → M.mem p a₀.rawStock → (M.atPair R q p ↔ AcrossRanks a₀ q p query)

theorem atlas (a₀ : Materials M δ W θ Tower νL Pool Par) : ∃ R, Atlas a₀ R := by
  obtain ⟨φ,law⟩ := represents
  obtain ⟨R,h⟩ := table a₀ φ
  obtain ⟨_,tm⟩ := a₀.lev.1
  have up β (bt : M.mem β (M.succ θ)) (db : M.mem δ β) K (kd : M.mem K (M.app W δ))
      q (qw : M.mem q M.omega) g (gm : M.Map g M.omega (M.app Tower β)) :=
    match_iff law (a₀.lev.trans a₀.ord bt) (a₀.lev.ordinals a₀.ord bt _ db)
      (inside_stage a₀ bt db _ kd) qw gm
  refine ⟨R,?_⟩
  intro q p qw raw
  apply (h.2 _ _ qw raw).trans
  constructor
  · rintro ⟨fr,tst⟩
    refine ⟨⟨raw,fr⟩,?_⟩
    intro β bt db K kd g gm
    exact (tst _ _ _ _ _ _ _ _ bt db (tm.2 _ bt).2 (a₀.satMap.2 _ bt).2 kd gm rfl rfl rfl).trans
      (up _ bt db _ kd _ qw _ gm)
  rintro ⟨⟨_,fr⟩,full⟩
  refine ⟨fr,?_⟩
  rintro β U S K g d m y bt db tu ss kd gm rfl rfl rfl
  rw [←map_at tm tu] at gm ⊢
  rw [←map_at a₀.satMap ss]
  exact (full _ bt db _ kd _ gm).trans (up _ bt db _ kd _ qw _ gm).symm

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
