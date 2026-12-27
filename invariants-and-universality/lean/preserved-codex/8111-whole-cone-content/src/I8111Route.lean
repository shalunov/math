import I8111Completion

/-! The first reached witness is stable on all subsequent prefixes. Its chosen answer depends only on the witness and first reply table. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


def Seen (T : Tree M) (H h : M.obj) :=
  ∃ i : N M, i ≤ depth T h ∧ M.mem (cut h i) H

def whenHit (T : Tree M) (H h : M.obj) :=
  pick (0 : N M) (Machine.Smallest (fun i => i ≤ depth T h ∧ M.mem (cut h i) H))

def hitNode (T : Tree M) (H h : M.obj) := cut h (whenHit T H h)

theorem seenD (T : Tree M) (a : V C u) (b : V C v) :
    D C (fun i => Seen T (u i) (v i)) := by
  apply D.exN
  let j := Num.norm (V.last C)
  exact (j.le (depthD T b.up)).and ((cutD b.up j).mem a.up)

theorem hitNodeD (T : Tree M) (a : V C u) (b : V C v) :
    V C (fun i => hitNode T (u i) (v i)) := by
  apply cutD b (i:=fun i => whenHit T (u i) (v i))
  apply Num.pick (r:=fun i => Machine.Smallest (fun j => j ≤ depth T (v i) ∧ M.mem (cut (v i) j) (u i)))
  let j := Num.norm (V.last C)
  apply D.and ((j.le (depthD T b.up)).and ((cutD b.up j).mem a.up))
  apply D.allN
  let n := Num.norm (V.last C.up)
  exact (n.lt j.up).imp ((n.le (depthD T b.up.up)).and ((cutD b.up.up n).mem a.up.up)).neg

theorem not_seen (a : Path T p) (g : ¬Hits M H p) (i : N M) : ¬Seen T H (cut p i) := by
  rintro ⟨j,t,h⟩
  rw [a.depth_eq] at t
  rw [a.1.cut_cut (down _) t] at h
  exact g ⟨_,h⟩

theorem first_hit (a : Path T p) (g : Hits M H p) :
    ∃ n : N M, M.mem (cut p n) H ∧ ∀ i : N M, n ≤ i →
      Seen T H (cut p i) ∧ hitNode T H (cut p i) = cut p n := by
  obtain ⟨n,u⟩ := Machine.least (P:=fun i => M.mem (cut p i) H)
    ((cutD (V.const p) (Num.norm (V.root M))).mem (V.const H)) g
  refine ⟨n,u.1,fun i l => ?_⟩
  have v : Machine.Smallest (fun j => j ≤ depth T (cut p i) ∧ M.mem (cut (cut p i) j) H) n := by
    refine ⟨⟨by rwa [a.depth_eq],by rw [a.1.cut_cut (down _) l]; exact u.1⟩,fun j b t => ?_⟩
    have h := t.2
    rw [a.1.cut_cut (down _) (le_of_lt (tll b l))] at h
    exact u.2 j b h
  refine ⟨⟨_,v.1⟩,?_⟩
  rw [hitNode,whenHit,pick_spec v (fun _ b => b.eq v),a.1.cut_cut (down _) l]

def route (T : Tree M) (P : M.obj) (k : N M) (L K E s h : M.obj) :=
  let H := goal T P k E
  if Seen T H h then raw M s (resume T k (chosen T P k K E (hitNode T H h)) h)
  else if M.mem h (zone T H) then advance T L H h
  else if depth T h = reply k then raw M E (offer T k H h)
  else raw M s (resume T k (response T P k E (cut h (reply k))) h)

theorem routeD (T : Tree M) (P : M.obj) (k : N M) (L K : M.obj)
    (a : V C u) (b : V C v) (h : V C d) :
    V C (fun i => route T P k L K (u i) (v i) (d i)) :=
  let q := goalD T P k a
  V.ite (seenD T q h)
    (IU8111.fstD (b.rd (resumeD T k (chosenD T P k K a (hitNodeD T q h)) h)))
    (V.ite (h.mem (zoneD T q)) (advanceD T L q h)
      (V.ite ((depthD T h).eq (Num.const _))
        (IU8111.fstD (a.rd (offerD T k q h)))
        (IU8111.fstD (b.rd (resumeD T k (responseCode T P k a (cutD h (Num.const _))) h)))))

end IU8111DC.TreeGame.Challenge.One
