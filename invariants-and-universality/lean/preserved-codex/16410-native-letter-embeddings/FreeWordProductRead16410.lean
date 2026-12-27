import FreeWordGroupEmbedding16410

/-! Read the actual group product as the normal form of the original
concatenated signed word, and as the literal concatenation when there
is no cancellation. No free-product uniqueness is imposed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

theorem product_read_join {S opp D n k f l r input u : M.obj} {G : GroupCode M}
    (char : ∀ z, M.mem z G.carrier ↔ Code M S M.omega opp z)
    (T : ProductTable M S G.carrier opp D G.mul)
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (off : NatOffset M n f)
    (L : M.Map l n S) (R : M.Map r k S) (left : Reduced M opp l) (right : Reduced M opp r)
    (J : JoinedMap M S n k f l r input)
    (U : NormalScan M G.carrier opp input (M.app f k) u) :
    G.prod (M.ordered n l) (M.ordered k r) = M.app u (M.app f k) := by
  have hL := (char _).mpr (code_read.mpr ⟨hn,L,left⟩)
  have hR := (char _).mpr (code_read.mpr ⟨hk,R,right⟩)
  obtain ⟨p,P,e⟩ := suffix_run_from_reduced_prefix char hn hk off L J left U
  exact (T.eval _ _ _ _ _ hL hR rfl hk R P).trans e

/-- If the actual joined finite word is reduced, its group product is
that very word, with the original internal length and letter graph. -/
theorem product_read_reduced_join {S opp D n k f l r input : M.obj} {G : GroupCode M}
    (char : ∀ z, M.mem z G.carrier ↔ Code M S M.omega opp z)
    (T : ProductTable M S G.carrier opp D G.mul)
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (off : NatOffset M n f)
    (L : M.Map l n S) (R : M.Map r k S) (left : Reduced M opp l) (right : Reduced M opp r)
    (J : JoinedMap M S n k f l r input) (red : Reduced M opp input) :
    G.prod (M.ordered n l) (M.ordered k r) = M.ordered (M.app f k) input := by
  have len := (off.map.2 _ hk).1
  obtain ⟨u,U,_⟩ := normalize char J.map len
  exact (product_read_join char T hn hk off L R left right J U).trans
    (original_reduced_prefix char J.map J.map len len (fun _ h => h) (fun _ _ => rfl) red U)

end IU16410.FreeWord
