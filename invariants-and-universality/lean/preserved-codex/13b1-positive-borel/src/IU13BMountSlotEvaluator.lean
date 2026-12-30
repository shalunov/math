import IU13BMountSlotAtomic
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

open Rule5.HistoryMark Rule5.Frame.Uniform
variable {tagger E₀ : M.obj}
variable (row : DeltaRow a₀ q E₀ tagger x y)
include row

theorem DeltaRow.evaluate (ht : M.mem η (M.succ θ)) (gm : M.Map g M.omega (M.app Tower η)) :
    M.atPair (M.app a₀.sats η) (Frame.packet M E₀ tagger M.empty M.empty) g ↔
      M.mem δ (M.app g q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lf,_,bf,env,nodes,atom,l,_,quant,_,_,truth⟩ :=
    a₀.ev _ _ ht (a₀.satMap.2 _ ht).2
  have nc := (nodes _).mpr ⟨_,_,row.token,(env _).mpr gm,rfl⟩
  obtain ⟨_,_,_,_,_,fl,_,bd⟩ := a₀.dec
  constructor
  · intro h
    rcases ((truth _).mp h).2 with m|⟨x,y,xl,_⟩|⟨b,_⟩
    · obtain ⟨_,_,_,eq,at'⟩ := ((atom _).mp m).2
      obtain ⟨eq',rfl⟩ := ordered_inj (M:=M) eq
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=M) eq'
      exact (row.atomic gm).mp at'
    · obtain ⟨_,_,_,eq,_,ed⟩ := (l.2 _ _ nc (Scope.frozen_target l xl)).mp xl
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=M) eq
      exact (row.no_child (d:=5) (by decide) (by decide) fl lf ed).elim
    · obtain ⟨_,_,_,eq,ed⟩ := ((quant _).mp b).2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=M) eq
      exact (row.no_child (d:=7) (by decide) (by decide) bd bf ed).elim
  · intro h
    exact (truth _).mpr ⟨nc,.inl ((atom _).mpr ⟨nc,_,_,_,rfl,(row.atomic gm).mpr h⟩)⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
