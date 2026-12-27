import Z8111Quasi

/-! The witnesses are fixed once outside the quantifier over agreeing histories. Only a matching next letter identifies a history’s reply prefix with the projected stem. -/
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


theorem Shared.agree (d : Shared c k s h z a Q w f)
    (u : M.mem y T.nodes) (l : reply k ≤ depth T y) (e : Agrees h y (ask k)) :
    Shared c k s y z a Q w f := by
  obtain ⟨v,m,_⟩ := d.repeat_at y u l e
  refine ⟨v,m,?_⟩
  intro p r j b
  exact d.repeat_at p r j (fun i t => (e i t).trans (b i t))

structure FixedOffer (c : ClosedPayoff T P) (k : N M) (s h z a Q w f B F X G t W : M.obj) : Prop where
  shared : Shared c k s h z a Q w f
  replies : ∀ x, M.mem x T.alphabet →
    (M.mem (snoc f (reply k) x) Q ↔ M.mem (snoc f (reply k) x) (carried T z (ask k))) ∧
    (M.mem (snoc f (reply k) x) (carried T z (ask k)) ↔ M.mem (snoc f (reply k) x) T.nodes) ∧
    (M.mem (snoc f (reply k) x) (carried T z (ask k)) → CanAnswer c k Q w f x)
  turn : Turn False (depth T f) ∧ ∀ i : N M,
    (Turn False (plus (depth T f) i) ↔ Turn True i) ∧
    (Turn True (plus (depth T f) i) ↔ Turn False i)
  guarded : Quasi T P k Q f B F X G t W
  reuse : ∀ y, M.mem y T.nodes → reply k ≤ depth T y → Agrees h y (ask k) →
    Shared c k s y z a Q w f ∧
    (Matched k y a → cut y (reply k) = f ∧ Quasi T P k Q (cut y (reply k)) B F X G t W ∧
      (finish k ≤ depth T y → CanAnswer c k Q w f (read M y (reply k).v)))

theorem Shared.fixed (d : Shared c k s h z a Q w f) (ac : Brief824.Relative.choice M.toSets) :
    ∃ B F X G t W, FixedOffer c k s h z a Q w f B F X G t W := by
  obtain ⟨B,F,X,G,t,v⟩ := d.readback.control ac
  have q := d.readback.quasi v
  refine ⟨B,F,X,G,t,_,d,fun _ u => ⟨d.readback.fair u,d.readback.original u,
    d.readback.respond u⟩,⟨?_,v.parity⟩,q,?_⟩
  · rw [v.length]
    exact reply_turn _
  intro y b l e
  have m := d.agree b l e
  refine ⟨m,fun r => ⟨m.matched.mp r,?_,fun j => m.next b j r⟩⟩
  rw [m.matched.mp r]
  exact q

theorem FixedOffer.hit_matched (d : FixedOffer c k s h z a Q w f B F X G t W)
    (u : M.mem y T.nodes) (l : reply k ≤ depth T y) (e : Agrees h y (ask k))
    (m : Matched k y a) (v : Body T W p) (j : reply k ≤ n) (b : M.mem (cut p n) X) :
    cut p (reply k) = cut y (reply k) ∧ ¬M.mem p P ∧
      ∃ i : N M, n ≤ i ∧ M.mem (cut p i) (missing T P) := by
  obtain ⟨eq,_,_⟩ := (d.reuse y u l e).2 m
  have len := d.shared.readback.stem_length
  obtain ⟨o,i,r,g,_⟩ := d.guarded.hit p v n (by rwa [len]) b
  refine ⟨?_,o,i,r,g⟩
  rw [eq,← len]
  exact (d.guarded.paths p v).2

end IU8111DC.TreeGame.Challenge.Fixed
