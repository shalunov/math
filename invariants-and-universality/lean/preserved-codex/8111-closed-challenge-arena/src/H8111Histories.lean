import H8111Letters

/-! A bounded check on the letters of one model-finite graph. Retention is a derived check, with no extra burden on the move. -/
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


def ValidAt (T : Tree M) (U : M.obj) (k : N M) (z : M.obj) (i : N M) :=
  Rule T U k i (carried T z i) (plain z (S i)) (carried T z (S i)) ∧
    Retains T (plain z (S i)) (carried T z (S i))

def Run (T : Tree M) (U : M.obj) (k n : N M) (z : M.obj) :=
  Maps M n.v (alphabet T) z ∧ ∀ i : N M, i < n → ValidAt T U k z i

theorem runD (T : Tree M) (U : M.obj) (k : N M) (e : Num C i) (v : V C a) :
    D C (fun t => Run T U k (i t) (a t)) := by
  apply D.and (mapsD e.v (V.const _) v)
  apply D.allN
  let l := Num.norm (V.last C)
  let w := plainD v.up l.s
  let u := carriedD T v.up l.s
  exact (l.lt e.up).imp ((ruleD T U k l (carriedD T v.up l) w u).and (retainsD T w u))

theorem run_empty (T : Tree M) (U : M.obj) (k : N M) : Run T U k 0 M.empty :=
  ⟨root_map _ _,fun _ e => (lt0 _ e).elim⟩

theorem inherit_at (w : ValidAt T U k z m) (e : Agrees y z n) (l : m < n) :
    ValidAt T U k y m := by
  rw [ValidAt,agree_carried e T (le_of_lt l),agree_plain e (Sle.mpr l),
    agree_carried e T (Sle.mpr l)]
  exact w

theorem Run.shorten (w : Run T U k n z) (l : m ≤ n) : Run T U k m (cut z m) :=
  ⟨w.1.clip (sub_of_le l),fun _ t =>
    inherit_at (w.2 _ (tll t l)) (fun _ h => cut_get z h) t⟩

theorem Run.state (w : Run T U k n z) (l : m ≤ n) :
    Retains T (plain z m) (carried T z m) := by
  rcases casesN m with rfl|⟨i,rfl⟩
  · rw [plain_zero,carried_zero,Retains,res_root]
    exact ⟨full_pruned _,T.root,fun _ h => h⟩
  exact (w.2 i (Sle.mp l)).2

theorem Run.projected (w : Run T U k n z) (l : m ≤ n) : M.mem (plain z m) T.nodes :=
  (w.state l).1.sub _ (w.state l).2.1

theorem Run.length (w : Run T U k n z) (l : m ≤ n) :
    depth T (plain z m) = m := (plain_map w.1 (sub_of_le l)).length

theorem Run.rule (w : Run T U k n z) (l : m < n) :
    Rule T U k m (carried T z m) (plain z (S m)) (carried T z (S m)) :=
  (w.2 m l).1

theorem Run.forward (w : Run T U k n z) (l : m ≤ n) :
    Below T (plain z m) (plain z n) := by
  rw [Below,w.length l,w.length (refl n)]
  exact ⟨l,plain_cut w.1 l⟩

theorem Run.append (w : Run T U k n z) (v : M.mem x T.alphabet)
    (a : Rule T U k n (carried T z n) (snoc (plain z n) n x) R) :
    Run T U k (S n) (snoc z n (M.ordered x R)) := by
  have h := rule_retains (w.state (refl n)).1 a
  have b := pair_letter v h.1.sub
  have e : Agrees (snoc z n (M.ordered x R)) z n := fun _ l => snoc_old _ _ l
  refine ⟨w.1.snoc_map b,fun i l => ?_⟩
  rcases ltS.mp l with rfl|j
  · rw [ValidAt,agree_carried e T (refl _),plain_snoc w.1 v h.1.sub,carried_s,
      snoc_last,snd_pair]
    exact ⟨a,h⟩
  exact inherit_at (w.2 _ j) e j

theorem Run.append_iff (w : Run T U k n z) (x R : M.obj) :
    Run T U k (S n) (snoc z n (M.ordered x R)) ↔
    M.mem x T.alphabet ∧ Rule T U k n (carried T z n) (snoc (plain z n) n x) R := by
  refine ⟨fun b => ?_,fun t => w.append t.1 t.2⟩
  have h := b.1.2 _ (next n)
  rw [snoc_last] at h
  obtain ⟨x',R',v,u,q⟩ := (letter T _).mp h
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) q
  have e : Agrees (snoc z n (M.ordered x R)) z n := fun _ l => snoc_old _ _ l
  have a := b.rule (next n)
  rw [agree_carried e T (refl _),plain_snoc w.1 v u,carried_s,snoc_last,snd_pair] at a
  exact ⟨v,a⟩

theorem Run.supply (w : Run T U k n z) (c : ClosedPayoff T U) :
    ∃ x R, M.mem (M.ordered x R) (alphabet T) ∧ Run T U k (S n) (snoc z n (M.ordered x R)) := by
  have d := w.state (refl n)
  obtain ⟨x,a,t⟩ := d.1.nextMove _ d.2.1
  rw [w.length (refl n)] at t
  obtain ⟨R,b⟩ := rule_exists c k n d.1 t
  exact ⟨x,R,pair_letter a (rule_retains d.1 b).1.sub,w.append a b⟩

end IU8111DC.TreeGame.Challenge
