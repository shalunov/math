import IU13BMountNearPermits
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
namespace Branch

theorem upper_short
    (ut : M.mem u e.atoms.types) (xt : M.mem x e.atoms.types)
    (ua : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (xa : M.atPair e.atoms.arity x (M.succ k))
    (ud : M.atPair e.atoms.domain u d) (xd : M.atPair e.atoms.domain x d)
    (truth : Loom.typeTruth M (M.app e.lang u) S g (M.app e.payload u))
    (rc : RawCut M M.omega a₀.F (M.succ k) (M.app e.payload u) (M.app e.payload x)) :
    Loom.typeTruth M (M.app e.lang x) S g (M.app e.payload x) := by
  have cut := (rawCut_iff a₀ ((M.laws.power_spec _ _).mp (e.pm.2 _ ut).1)).mp rc
  intro p
  rw [cut p,truth p,e.langs _ _ _ xt xd xa p,e.langs _ _ _ ut ud ua p]
  exact ⟨fun ⟨⟨⟨c,_⟩,s⟩,f⟩ => ⟨⟨c,f⟩,s⟩,
    fun ⟨⟨c,f⟩,s⟩ => ⟨⟨⟨c,fun _ h => below_top (f _ h)⟩,s⟩,f⟩⟩

theorem lift_permits {Z Ω R Sat L Pay Catalog T k ν η q p δ Types Dom Ar High Cap Exc Max In Inc Stretch root mark β F Γ pair : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Z X) (h1 : M.mem Ω X) (h2 : M.mem R X) (h3 : M.mem Sat X) (h4 : M.mem L X) (h5 : M.mem Pay X) (h6 : M.mem Catalog X) (h7 : M.mem T X) (h8 : M.mem k X) (h9 : M.mem ν X) (h10 : M.mem η X) (h11 : M.mem q X) (h12 : M.mem p X) (h13 : M.mem δ X) (h14 : M.mem Types X) (h15 : M.mem Dom X) (h16 : M.mem Ar X) (h17 : M.mem High X) (h18 : M.mem Cap X) (h19 : M.mem Exc X) (h20 : M.mem Max X) (h21 : M.mem In X) (h22 : M.mem Inc X) (h23 : M.mem Stretch X) (h24 : M.mem root X) (h25 : M.mem mark X) (h26 : M.mem β X) (h27 : M.mem F X) (h28 : M.mem Γ X) (h29 : M.mem pair X)
    (law : Permits M Z Ω R Sat L Pay Catalog T k ν η q p δ Types Dom Ar High Cap Exc Max In Inc Stretch root mark β F Γ pair) :
    Permits M (M.app f Z) (M.app f Ω) (M.app f R) (M.app f Sat) (M.app f L) (M.app f Pay) (M.app f Catalog) (M.app f T) (M.app f k) (M.app f ν) (M.app f η) (M.app f q) (M.app f p) (M.app f δ) (M.app f Types) (M.app f Dom) (M.app f Ar) (M.app f High) (M.app f Cap) (M.app f Exc) (M.app f Max) (M.app f In) (M.app f Inc) (M.app f Stretch) (M.app f root) (M.app f mark) (M.app f β) (M.app f F) (M.app f Γ) (M.app f pair) := by
  let row : Nat → M.obj := push Z (push Ω (push R (push Sat (push L (push Pay (push Catalog (push T (push k (push ν (push η (push q (push p (push δ (push Types (push Dom (push Ar (push High (push Cap (push Exc (push Max (push In (push Inc (push Stretch (push root (push mark (push β (push F (push Γ (fun _ => pair)))))))))))))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (push_read h17 (push_read h18 (push_read h19 (push_read h20 (push_read h21 (push_read h22 (push_read h23 (push_read h24 (push_read h25 (push_read h26 (push_read h27 (push_read h28 (fun _ => h29)))))))))))))))))))))))))))))
  exact (transport_local (permits_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29) el tx tp 29 row h29 (fun i _ => valid i)).mp law

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
