import Z8111Ask

/-! The readback depends only on the fixed prefix. The next original letter is tested separately. -/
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


def Matched (k : N M) (h a : M.obj) := read M h (ask k).v = a

theorem cut_agrees (u : M.mem h T.nodes) (v : M.mem y T.nodes)
    (l : n ≤ depth T h) (m : n ≤ depth T y) :
    Agrees h y n ↔ cut h n = cut y n := by
  constructor
  · intro d
    apply ((finite_node (T:=T) u).clip (sub_of_le l)).extN
      ((finite_node (T:=T) v).clip (sub_of_le m))
    intro i e
    rw [clip_get _ e,clip_get _ e,d i e]
  intro e i t
  rw [← cut_get h t,e,cut_get _ t]

theorem Announcement.same (d : Announcement c k s g z a Q w f)
    {z' a' Q' w' f' : M.obj} (e : Announcement c k s g z' a' Q' w' f') :
    z = z' ∧ a = a' ∧ Q = Q' ∧ w = w' ∧ f = f' := by
  have j := d.inverse.symm.trans e.inverse
  subst z'
  obtain ⟨p,q⟩ := op_inj (M:=M) (d.chosen.symm.trans e.chosen)
  subst a' Q'
  exact ⟨rfl,rfl,rfl,d.successor.trans e.successor.symm,d.stem.trans e.stem.symm⟩

theorem Announcement.match_iff (d : Announcement c k s (cut h (ask k)) z a Q w f)
    (v : M.mem h T.nodes) (l : reply k ≤ depth T h) :
    Matched k h a ↔ cut h (reply k) = f := by
  have e := (finite_node (T:=T) v).split (n:=ask k) (sub_of_le l)
  constructor
  · intro u
    change read M h (ask k).v = a at u
    rw [u] at e
    exact e.trans d.stem.symm
  intro q
  have j : read M (cut h (reply k)) (ask k).v = a := by
    rw [q,d.stem,snoc_last]
  rwa [cut_get _ (earlier k)] at j

structure Shared (c : ClosedPayoff T P) (k : N M) (s h z a Q w f : M.obj) : Prop where
  readback : Announcement c k s (cut h (ask k)) z a Q w f
  matched : Matched k h a ↔ cut h (reply k) = f
  repeat_at : ∀ y, M.mem y T.nodes → reply k ≤ depth T y → Agrees h y (ask k) →
    Announcement c k s (cut y (ask k)) z a Q w f ∧
    (Matched k y a ↔ cut y (reply k) = f) ∧
    (∀ z' a' Q' w' f', Announcement c k s (cut y (ask k)) z' a' Q' w' f' →
      z = z' ∧ a = a' ∧ Q = Q' ∧ w = w' ∧ f = f')

theorem read_prefix (sh : Shell T P k (arena c k)) (v : Strategy (arena c k) True s)
    (u : M.mem h T.nodes) (l : reply k ≤ depth T h) :
    ∃ z a Q w f, Shared c k s h z a Q w f := by
  have t := ll (le_of_lt (earlier k)) l
  obtain ⟨z,a,Q,w,f,d⟩ := announce sh v (T.closed _ u _ t) (dcut u t)
  refine ⟨z,a,Q,w,f,d,d.match_iff u l,?_⟩
  intro y b j o
  have eq := (cut_agrees u b t (ll (le_of_lt (earlier k)) j)).mp o
  have q : Announcement c k s (cut y (ask k)) z a Q w f := eq ▸ d
  exact ⟨q,q.match_iff b j,fun _ _ _ _ _ e => q.same e⟩

end IU8111DC.TreeGame.Challenge.Fixed
