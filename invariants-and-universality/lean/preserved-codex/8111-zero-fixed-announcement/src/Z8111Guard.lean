import Z8111Reply

/-! All tests start at the original reply depth. The guard is evaluated on the actual prefix before each move. -/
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


def Seen (T : Tree M) (k : N M) (X g : M.obj) :=
  ∃ i : N M, reply k ≤ i ∧ i ≤ depth T g ∧ M.mem (cut g i) X

def Active (T : Tree M) (P : M.obj) (k : N M) (X g : M.obj) :=
  Seen T k X g ∧ ¬Seen T k (missing T P) g

def Guarded (T : Tree M) (P : M.obj) (k : N M) (X t g : M.obj) :=
  ∀ i : N M, i < depth T g → Active T P k X (cut g i) → Turn False i →
    read M g i.v = read M t (cut g i)

def kept (T : Tree M) (P : M.obj) (k : N M) (Q f X t : M.obj) :=
  Chart.part M (residual T Q f) (Guarded T P k X t)

theorem seenD (T : Tree M) (k : N M) (X : M.obj) (u : V C b) :
    D C (fun j => Seen T k X (b j)) := by
  apply D.exN
  let i := Num.norm (V.last C)
  exact ((Num.const (reply k)).le i).and
    ((i.le (depthD T u.up)).and ((cutD u.up i).mem (V.const X)))

theorem activeD (T : Tree M) (P : M.obj) (k : N M) (X : M.obj) (u : V C b) :
    D C (fun j => Active T P k X (b j)) :=
  (seenD T k X u).and (seenD T k (missing T P) u).neg

theorem guardedD (T : Tree M) (P : M.obj) (k : N M) (X t : M.obj) (u : V C b) :
    D C (fun j => Guarded T P k X t (b j)) := by
  apply D.allN
  let i := Num.norm (V.last C)
  let g := cutD u.up i
  exact (i.lt (depthD T u.up)).imp ((activeD T P k X g).imp
    ((turnD False i).imp ((u.up.rd i.v).eq ((V.const t).rd g))))

theorem kept_iff (T : Tree M) (P : M.obj) (k : N M) (Q f X t g : M.obj) :
    M.mem g (kept T P k Q f X t) ↔ M.mem g (residual T Q f) ∧ Guarded T P k X t g :=
  Chart.part_spec (guardedD T P k X t (V.root M)) g

theorem Seen.start (d : Seen T k X g) : reply k ≤ depth T g := by
  obtain ⟨_,u,v,_⟩ := d
  exact ll u v

theorem before (l : depth T g < reply k) (X : M.obj) : ¬Seen T k X g :=
  fun d => nlt d.start l

theorem Seen.current (v : M.mem g T.nodes) (d : reply k ≤ depth T g) (u : M.mem g X) :
    Seen T k X g :=
  ⟨_,d,refl _,by rw [(finite_node (T:=T) v).cut_self]; exact u⟩

theorem Seen.on_cut (v : M.mem g T.nodes) (l : n ≤ depth T g) :
    Seen T k X (cut g n) ↔ ∃ i : N M, reply k ≤ i ∧ i ≤ n ∧ M.mem (cut g i) X := by
  unfold Seen
  rw [dcut v l]
  apply exists_congr
  intro i
  apply and_congr Iff.rfl
  apply and_congr_right
  intro h
  rw [(finite_node (T:=T) v).cut_cut (sub_of_le l) h]

theorem Guarded.initial (d : Guarded T P k X t g) (u : M.mem g T.nodes)
    (l : n ≤ depth T g) : Guarded T P k X t (cut g n) := by
  intro i e
  rw [dcut u l] at e
  rw [(finite_node (T:=T) u).cut_cut (sub_of_le l) (le_of_lt e),cut_get _ e]
  exact d i (tll e l)

theorem untriggered (v : M.mem g T.nodes) (u : ¬Seen T k X g) (P t : M.obj) :
    Guarded T P k X t g := by
  intro i l a
  obtain ⟨j,h,e,b⟩ := (Seen.on_cut v (le_of_lt l)).mp a.1
  exact (u ⟨j,h,ll e (le_of_lt l),b⟩).elim

theorem through_stem (u : M.mem g T.nodes) (l : depth T g ≤ reply k) (P X t : M.obj) :
    Guarded T P k X t g := by
  intro i h a
  have b := a.1.start
  rw [dcut u (le_of_lt h)] at b
  exact (nlt (ll l b) h).elim

end IU8111DC.TreeGame.Challenge.Fixed
