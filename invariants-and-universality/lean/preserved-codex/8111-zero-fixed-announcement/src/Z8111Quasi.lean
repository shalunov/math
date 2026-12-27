import Z8111Hit

/-! The guarded quasitree uses precisely the announced legal nodes, retaining the stem and every move of the local opponent. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Fixed
universe u
variable {M : Model.{u}}
open Classical
open Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {b e : Γ → M.obj} {i j : Γ → N M}
variable {T L : Tree M} {B F G H P Q R U W X a f g h p s t w x y z : M.obj} {k n m l : N M}
variable {c : ClosedPayoff T P}


structure Quasi (T : Tree M) (P : M.obj) (k : N M) (Q f B F X G t W : M.obj) : Prop where
  data : Control T P k Q f B F X G t
  exact_tree : W = kept T P k Q f X t
  same_nodes : residual T Q f = Q
  pruned : Pruned T W
  stem : M.mem f W
  sub : M.sub W Q
  fixed : ∀ g, depth T g ≤ depth T f → (M.mem g W ↔ cut f (depth T g) = g)
  readback : ∀ g, M.mem g W ↔ M.mem g Q ∧ Guarded T P k X t g
  moves : ∀ g, M.mem g W → ∀ x, M.mem x T.alphabet →
    (M.mem (snoc g (depth T g) x) W ↔ M.mem (snoc g (depth T g) x) Q ∧ Permits T P k X t g x)
  free : ∀ g, M.mem g W → ∀ x, M.mem x T.alphabet →
    (¬Seen T k X g ∨ Seen T k (missing T P) g ∨ Turn True (depth T g)) →
    (M.mem (snoc g (depth T g) x) W ↔ M.mem (snoc g (depth T g) x) Q)
  opponent : ∀ g, M.mem g W → ∀ i : N M, depth T g = plus (depth T f) i →
    Turn False i → ∀ x, M.mem x T.alphabet →
    (M.mem (snoc g (depth T g) x) W ↔ M.mem (snoc g (depth T g) x) Q)
  active : ∀ g, M.mem g W → Active T P k X g → M.mem g X ∧
    ∀ x, M.mem x T.alphabet → M.mem (snoc g (depth T g) x) W →
      Lower M X G g (snoc g (depth T g) x)
  forced : ∀ g, M.mem g W → Active T P k X g → Turn False (depth T g) →
    M.mem (read M t g) T.alphabet ∧ M.mem (snoc g (depth T g) (read M t g)) W ∧
    Lower M X G g (snoc g (depth T g) (read M t g)) ∧
    ∀ x, M.mem x T.alphabet → (M.mem (snoc g (depth T g) x) W ↔ x = read M t g)
  paths : ∀ p, Body T W p → Body T Q p ∧ cut p (depth T f) = f
  hit : ∀ p, Body T W p → ∀ n : N M, depth T f ≤ n → M.mem (cut p n) X →
    ¬M.mem p P ∧ ∃ m : N M, n ≤ m ∧ M.mem (cut p m) (missing T P) ∧
      M.mem (cut p m) (goals (data.tree.res data.at_stem).tree (missing T P))

theorem Announcement.quasi (d : Announcement c k s g z a Q w f)
    (v : Control T P k Q f B F X G t) : Quasi T P k Q f B F X G t (kept T P k Q f X t) := by
  have e := confined d.second.2.2.1
  refine ⟨v,rfl,e,v.original,v.retains,?_,fun _ i => v.prefix i,?_,?_,?_,
    fun _ b _ l j _ u => v.local_all b l j u,
    fun _ b r => ⟨v.inside b r,fun _ u h => v.drop b r u h⟩,
    fun _ b r j => v.forced b r j,fun _ b => v.trace b,
    fun _ b _ l j => v.hit_on_entry c b l j⟩
  · intro y h
    exact res_sub T Q f y (v.pruning.sub y h)
  · intro y
    rw [kept_iff,e]
  · intro y h x m
    rw [step v.tree h m,e]
  intro y h x m r
  rw [v.free h m r,e]

theorem Quasi.immediate (d : Quasi T P k Q f B F X G t W)
    (e : ¬M.mem f X) (u : M.mem x T.alphabet) :
    M.mem (snoc f (depth T f) x) W ↔ M.mem (snoc f (depth T f) x) Q := by
  apply d.free f d.stem x u
  left
  rintro ⟨i,l,h,r⟩
  rw [← d.data.length] at l
  rw [anti h l,(finite_node (T:=T) (d.pruned.sub _ d.stem)).cut_self] at r
  exact e r

end IU8111DC.TreeGame.Challenge.Fixed
