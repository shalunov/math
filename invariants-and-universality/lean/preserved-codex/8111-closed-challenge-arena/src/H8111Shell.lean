import H8111Certificates

/-! The constructive arena result. The fields describe a tree and a finite decision, with no higher strategy transformation. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


structure Shell (T : Tree M) (U : M.obj) (k : N M) (L : Tree M) : Prop where
  letters : L.alphabet = alphabet T
  positions : L.nodes = histories T U k
  transitions : ∀ z, M.mem z L.nodes → ∀ x R,
    let n := depth L z
    M.mem (snoc z n (M.ordered x R)) L.nodes ↔
      M.mem x T.alphabet ∧ Rule T U k n (carried T z n) (snoc (plain z n) n x) R
  fixes : Fixes L T (ev k) (projectionGraph T U k) (inverseGraph T k)
  canonicalAt : ∀ f, M.mem f (slice T (ev k)) → read M (inverseGraph T k) f = canonical T f
  labels : ∀ z, M.mem z L.nodes → ∀ n, n ≤ depth L z → n ≤ ev k →
    carried T z n = residual T T.nodes (plain z n)
  turns : ∀ r : Prop, ∀ z, M.mem z L.nodes →
    (Turn r (depth T (read M (projectionGraph T U k) z)) ↔ Turn r (depth L z))
  announcement : ∀ z, M.mem z L.nodes → S (ev k) ≤ depth L z →
    Second T (plain z (S (ev k))) (carried T z (ev k)) (carried T z (S (ev k)))
  response : ∀ z, M.mem z L.nodes → S (S (ev k)) ≤ depth L z →
    Answer T U (carried T z (S (ev k))) (plain z (S (S (ev k)))) (carried T z (S (S (ev k))))
  continuation : ∀ z, M.mem z L.nodes → S (S (ev k)) ≤ depth L z →
    carried T z (depth L z) = residual T (carried T z (S (S (ev k)))) (plain z (depth L z))
  exclusiveAt : ∀ z, (M.mem z (positive T U k) ∨ M.mem z (negative T U k) ↔
    M.mem z L.nodes ∧ depth L z = S (S (ev k))) ∧
    ¬ (M.mem z (positive T U k) ∧ M.mem z (negative T U k))
  pullback : ∀ p, M.mem p (payoff T U k) ↔
    Path L p ∧ M.mem (project M (projectionGraph T U k) p) U
  decision : ∀ p, Path L p →
    (M.mem p (payoff T U k) ↔ M.mem (cut p (S (S (ev k)))) (positive T U k)) ∧
    (¬ M.mem p (payoff T U k) ↔ M.mem (cut p (S (S (ev k)))) (negative T U k))
  topology : (chart L).IsOpen ((chart L).test (payoff T U k)) ∧ ClosedPayoff L (payoff T U k)

theorem closed_challenge (T : Tree M) (U : M.obj) (k : N M) (c : ClosedPayoff T U)
    (ac : Brief824.Relative.choice M.toSets) : Shell T U k (arena c k) :=
  ⟨rfl,rfl,fun _ h => arena_snoc c k h,fixing c k,fun _ e => inverse_read e,
    fun _ h _ l w => ((arena_iff c k _).mp h).before l w,fun r => (parity_fixed c k r).2,
    fun _ h v => ((arena_iff c k _).mp h).question v,
    fun _ h v => ((arena_iff c k _).mp h).answer v,
    fun _ h v => ((arena_iff c k _).mp h).after (refl _) v,
    partition ac c k,payoff_iff c k,fun _ v => decide_at c v,clopen c k⟩

theorem relative_challenge (p : Real M) (T : Tree (Packed.relative p))
    (U : (Packed.relative p).obj) (k : N (Packed.relative p)) (c : ClosedPayoff T U) :
    Shell T U k (arena c k) :=
  closed_challenge T U k c (Packed.origin p).zfc.2

end IU8111DC.TreeGame.Challenge
