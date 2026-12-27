import I8111Levels

/-! Literal moves before the challenge and their reconstruction in the arena. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Responds (M : Model.{u}) (r : Prop) (μ : M.obj → M.obj → M.obj) (s p : M.obj) :=
  ∀ i : N M, Turn r i → read M p i.v = μ s (cut p i)

theorem responds {D : Tree M} {r : Prop} {μ : M.obj → M.obj → M.obj}
    (b : Causal D T r μ) (ac : Brief824.Relative.choice M.toSets) (v : Strategy D r s)
    (a : Path T p) (e : Follows M r (whole D T r (table D T r μ) s) p) : Responds M r μ s p := by
  rw [b.recover ac v] at e
  exact fun i o => (e i i.ok o).trans ((b.move_exact _ _).get (a.own o i.ok))

theorem prior {r : Prop} (v : Strategy (arena c k) r s) (a : Path T p)
    (e : ∀ i : N M, i < ask k → Turn r i →
      read M p i.v = raw M s (read M (inverseGraph T k) (cut p i))) :
    Obeys (M:=M) r s (read M (inverseGraph T k) (cut p (ask k))) (ask k).v := by
  have l := a.depth_eq (ask k)
  have u := (slice_iff T (ask k) _).mpr ⟨a.2 (ask k),by rw [l]; exact refl _⟩
  have q (i : N M) (b : i ≤ ask k) :
      cut (read M (inverseGraph T k) (cut p (ask k))) i =
        read M (inverseGraph T k) (cut p i) := by
    rw [(fixing c k).initial _ u i (by rwa [l]),a.1.cut_cut (down _) b]
  intro i d o
  have m : i < ask k := d
  have y := (short_step v (a.2 i) (by rwa [a.depth_eq]) (by rw [a.depth_eq]; exact le_of_lt m)).2
    (by rwa [a.depth_eq])
  rw [a.depth_eq,← e i m o,← a.edge] at y
  rw [← cut_get _ (next i),q _ (Sle.mpr m),y,snoc_last,q i (le_of_lt m)]

theorem action_causal (ac : Brief824.Relative.choice M.toSets) (o : Ordered T L)
    (c : ClosedPayoff T P) (k : N M) :
    Causal (arena c k) T True (action T P k L) :=
  ⟨fun x h => actionD T P k L x h,action_legal ac o,action_trim ac o⟩

theorem before (a : Path T p) (e : Responds M True (action T P k L) s p)
    (l : n ≤ ask k) (r : Turn True n) :
    read M p n.v = raw M s (read M (inverseGraph T k) (cut p n)) := by
  rw [e n r,action,ite_eq_left (show depth T (cut p n) ≤ ask k by rwa [a.depth_eq])]

theorem follow_stem (v : Strategy (arena c k) True s) (u : Path T p) (e : Responds M True (action T P k L) s p)
    (j : Fixed.Shared c k s (cut p (reply k)) z a Q w f) :
    cut p (reply k) = f ∧ Obeys (M:=M) True s z (ask k).v := by
  have b := j.readback.inverse
  rw [u.1.cut_cut (down _) (le_of_lt (earlier k))] at b
  constructor
  · have x : Fixed.Matched k (cut p (reply k)) a := by
      rw [Fixed.Matched,cut_get _ (earlier k),before u e (refl _) (ask_turn k),b,Phase.raw,j.readback.chosen,fst_pair]
    have h := j.matched.mp x
    rwa [u.1.cut_cut (down _) (refl _)] at h
  rw [← b]
  exact prior (c:=c) (k:=k) (s:=s) v u (fun _ l => before u e (le_of_lt l))

end IU8111DC.TreeGame.Challenge.Zero
