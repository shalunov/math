import IU641Game
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open InvariantsUniversality.Chapter6
namespace TailLift
variable {s : Fn M} {R I x y B : M.obj}

variable {H : M.obj}

def Ready (R x : M.obj) := ∀ k w, ∃ m, Follows M R x k w m
def Near (x y : M.obj) (b : N M) :=
  ∀ i, i < b → (M.mem i.v x ↔ M.mem i.v y)

def call (R x : M.obj) (i w : N M) :=
  reply M R x (cp i (lo w)) (hi w)
def respond (H R x : M.obj) (i w : N M) :=
  val M H (cp (cp i (lo w)) (call R x i w))
def tick (H R x : M.obj) (i w : N M) :=
  cp (cp (lo w) (cp (call R x i w) (respond H R x i w)))
    (jump M R (cp i (lo w)) (hi w) (call R x i w))
def state (H R x : M.obj) := iter (cp 0 0) (tick H R x)
def move (R H x : M.obj) (i : N M) := call R x i (state H R x i)
def ans (H R x : M.obj) (i : N M) := respond H R x i (state H R x i)

theorem callN (R : M.obj) {x : Γ → M.obj} {i w : Γ → N M}
    (hx : V A x) (hi : Num A i) (hw : Num A w) :
    Num A (fun a => call R (x a) (i a) (w a)) := by
  unfold call reply
  apply Num.pick
  unfold IsFirst Follows jump
  fw

theorem tickN (H R : M.obj) {x : Γ → M.obj} {i w : Γ → N M}
    (hx : V A x) (hi : Num A i) (hw : Num A w) :
    Num A (fun a => tick H R (x a) (i a) (w a)) := by
  unfold tick respond jump
  repeat' first | with_reducible apply callN | with_reducible apply Num.put | fo2

theorem stateN (H R : M.obj) {x : Γ → M.obj} {i : Γ → N M}
    (hx : V A x) (hi : Num A i) : Num A (fun a => state H R (x a) (i a)) :=
  Num.iter (s:=fun a => tick H R (x a)) (Num.const _) hi
    (tickN H R hx.up.up (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem ansV (H R : M.obj) {x : Γ → M.obj} (hx : V A x) :
    FnV A (fun a => ans H R (x a)) := by
  unfold FnV ans respond
  repeat' first | with_reducible apply stateN | with_reducible apply callN | fo2

theorem ansIn (H R x : M.obj) : Inside (ans H R x) :=
  (ansV (A:=base M) H R (V.const x)).internal M.empty

theorem zero (H R x : M.obj) : state H R x (0 : N M) = cp 0 0 :=
  iter_zero _ (fun a b => tickN H R (V.const x) a b)

theorem succ (H R x : M.obj) (i : N M) :
    state H R x (S i) = tick H R x i (state H R x i) :=
  iter_succ _ (fun a b => tickN H R (V.const x) a b) i

theorem follows (a : Ready R x) (k w : N M) :
    IsFirst (Follows M R x k w) (reply M R x k w) := by
  obtain ⟨m,h⟩ := first_exists (p:=Follows M R x k w) (by unfold Follows jump; fw) (a _ _)
  unfold reply
  rw [pick_spec h (fun _ t => first_unique t h)]
  exact h

theorem play (g : Win I (val M H)) (e : ∀ n, val M R n = lo (val M H n))
    (a : Ready R x) (hx : M.mem x (cantor M)) :
    codeClass M (witness (ans H R x)) = read M I (cls1 M (unpack M x)) := by
  let p := move R H x
  let q := ans H R x
  have hp : Inside p := graph_exists (callN R (V.const x) (Num.norm (V.root M))
    (stateN H R (V.const x) (Num.norm (V.root M))))
  have hq : Inside q := ansIn _ _ _
  have hist := hist_calc (c:=fun i => lo (state H R x i)) hp hq
    (graph_exists (stateN H R (V.const x) (Num.norm (V.root M))).lo)
    (by rw [zero,lo_cp]) (by intro i; rw [succ,tick,lo_cp]; rfl)
  have wordEq := word_calc (c:=fun i => hi (state H R x i)) hp hq
    (graph_exists (stateN H R (V.const x) (Num.norm (V.root M))).hi)
    (by rw [zero,hi_cp]) (by intro i; rw [succ,tick,hi_cp,jump,e]; rfl)
  have hit := g.2 p q hp hq (fun n => by rw [hist]; rfl)
  have whole : x = (input p q).v := by
    let y : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
    apply congrArg Real.v (show y = input p q from ?_)
    apply Real.by_mem
    intro i
    obtain ⟨j,b,m⟩ := first_exists (p:=fun j => i < lo (word p q (S j)))
      (by apply Num.lt (Num.const _); apply Num.lo; apply Num.word (FnV.fixed hp) (FnV.fixed hq); fo)
      ⟨i,tll (next _) ((words hp hq).size _)⟩
    have l : lo (word p q j) ≤ i := by
      rcases casesN j with rfl|⟨j,rfl⟩
      · rw [word_zero hp hq,lo_zero]; exact zle _
      exact (total _ _).resolve_right (m _ (next _))
    unfold input
    have r : stream p q i = look (word p q (S j)) i := (words hp hq).readout b
    rw [(hp.stream hq).spec.2,r]
    rw [wordEq] at l
    rw [wordEq,succ,tick,hi_cp] at b ⊢
    exact (follows a _ _).1 i l b
  exact hit.trans (congrArg (fun z => read M I (cls1 M (unpack M z))) whole.symm)

end TailLift
end IU641.FO
