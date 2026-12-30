import IU13BMountWitnessKeys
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

def Registered (N : ZFCModel.{0}) (Ω Bank Raw Atlas Registry Domains Arity Payload Free z v u : N.obj) :=
  ∃ k q n τ d p K L r m b B,
    N.mem k Ω ∧ q = N.succ k ∧ n = N.succ q ∧ N.atPair Arity u n ∧ N.atPair Arity v n ∧
    N.atPair Domains u d ∧ N.atPair Domains v τ ∧ N.mem τ d ∧
    N.mem p Raw ∧ N.atPair Atlas q p ∧ N.mem K Bank ∧ N.atPair Registry q K ∧
    L = N.ordered K v ∧ r = N.ordered z L ∧ m = N.pair r r ∧ b = N.ordered p m ∧
    N.atPair Payload u B ∧ N.mem b B ∧ (∀ i, N.atPair Free b i → N.mem i q)

theorem register (e : Equipped a₀ Tree Subtype High Cap) (R A : M.obj) :
    ∃ L, M.Rel e.atoms.types e.atoms.types L
      (Registered M M.omega (M.app W δ) a₀.rawStock R A e.atoms.domain e.atoms.arity
        e.payload a₀.free (M.app a₀.enc M.empty)) := by
  exact M.relate e.atoms.types e.atoms.types
    (push M.omega (push (M.app W δ) (push a₀.rawStock (push R (push A
      (push e.atoms.domain (push e.atoms.arity (push e.payload
        (push a₀.free (M.env (M.app a₀.enc M.empty)))))))))))
    (fun r => Registered M (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) (r 11) (r 0) (r 1))
    (by unfold Registered; sets16410)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
