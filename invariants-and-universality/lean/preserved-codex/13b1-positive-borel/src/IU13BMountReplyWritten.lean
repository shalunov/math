import IU13BMountReplyRaw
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
def Written (N : ZFCModel.{0}) (U Tape Inputs h y n Nxt Bit x l k t u v s : N.obj) : Prop :=
  ∃ old, N.mem old U ∧ ∃ new, N.mem new U ∧ ∃ packet, N.mem packet U ∧ ∃ xs, N.mem xs U ∧ 
  
  N.atPair Tape h old ∧ N.atPair Tape y new ∧ N.sub old new ∧
  N.atPair new n packet ∧ PacketAt N packet n l k t u v x s ∧
  N.atPair Inputs y xs ∧ N.Map xs Nxt Bit ∧ N.atPair xs n x

theorem Written_code (Tape Inputs h y n Nxt Bit x l k t u v s : Nat) :
    Scope.codesIn (fun N U r => Written N U (r Tape) (r Inputs) (r h) (r y) (r n) (r Nxt) (r Bit) (r x) (r l) (r k) (r t) (r u) (r v) (r s)) :=
  changeCode (ciSome (ciSome (ciSome (ciSome (ciAnd (ciEntry (Tape+4) (h+4) 3)
      (ciAnd (ciEntry (Tape+4) (y+4) 2)
      (ciAnd (ciSub 3 2)
      (ciAnd (ciEntry 2 (n+4) 1)
      (ciAnd (packet_code 1 (n+4) (l+4) (k+4) (t+4) (u+4) (v+4) (x+4) (s+4))
      (ciAnd (ciEntry (Inputs+4) (y+4) 0)
      (ciAnd (ciMap 0 (Nxt+4) (Bit+4))
      (ciEntry 0 (n+4) (x+4)))))))))))))
    (fun _ _ _ => Iff.rfl)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
