import IU8101OpenRows

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {Y d c : M.obj}

def closure (M : Model.{u}) (Y d U : M.obj) :=
  Chart.part M Y (fun x => ∀ n : N M, ∃ y, M.mem y U ∧ Close M d n x y)
theorem closureV {Y d U : Γ → M.obj} (a : V A Y) (b : V A d) (v : V A U) :
    V A (fun t => closure M (Y t) (d t) (U t)) := by
  unfold closure Chart.part Close Sets.atPair
  apply V.pick (V.const _)
  fd
theorem mem_closure (Y d U x : M.obj) : M.mem x (closure M Y d U) ↔
    M.mem x Y ∧ ∀ n : N M, ∃ y, M.mem y U ∧ Close M d n x y := by
  unfold closure
  apply Chart.part_spec
  unfold Close Sets.atPair
  fd

theorem contained (p : Polish M Y d c R) (u : M.sub U Y) : M.sub U (closure M Y d U) := by
  intro x hx
  have h := u x hx
  exact (mem_closure _ _ _ _).mpr ⟨h,fun n => ⟨x,hx,(p.dist.balls _ _ _ h h).mpr (p.dist.diag _ _ h)⟩⟩

def anchor (M : Model.{u}) (c U : M.obj) :=
  pick 0 (Machine.Smallest (fun n : N M => M.mem (read M c n.v) U))
theorem anchorN {c U : Γ → M.obj} (a : V A c) (v : V A U) :
    Num A (fun t => anchor M (c t) (U t)) := by
  unfold anchor Machine.Smallest
  apply Num.pick
  fd

def insideRow (M : Model.{u}) (c U : M.obj) := tab M M.omega fun j =>
  if M.mem (read M c j) U then read M c j else read M c (anchor M c U).v

theorem insideV {c U : Γ → M.obj} (a : V A c) (v : V A U) :
    V A (fun t => insideRow M (c t) (U t)) := by
  unfold insideRow tab
  apply V.pick (V.const _)
  apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.ex
  let i := V.last A.up.up
  let b := a.up.up.up
  let l := v.up.up.up
  exact (i.mem (V.const M.omega)).and ((V.last _).up.eq (i.ord
    (V.ite ((b.rd i).mem l) (b.rd i) (b.rd (anchorN b l).v))))

theorem inside_spec (c U : M.obj) : On M M.omega (insideRow M c U) ∧
    ∀ j : N M, read M (insideRow M c U) j.v =
      if M.mem (read M c j.v) U then read M c j.v else read M c (anchor M c U).v := by
  have u := tab_spec M.omega (V.ite (((V.const c).rd (V.root M)).mem (V.const U))
    ((V.const c).rd (V.root M)) (V.const (read M c (anchor M c U).v)))
  exact ⟨u.1,fun j => u.2 _ j.ok⟩

theorem row_in (p : Polish M Y d c R) (u : M.sub U Y) (o : OpenIn M Y d U)
    (e : ∃ x, M.mem x U) (j : N M) : M.mem (read M (insideRow M c U) j.v) U := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨n,k⟩ := o x (u _ hx) hx
  obtain ⟨i,b⟩ := p.dense.2.2.1 x (u _ hx) n
  let P := fun l : N M => M.mem (read M c l.v) U
  obtain ⟨l,t⟩ := Machine.least (P:=P) (((V.const c).rd (Num.norm (V.root M)).v).mem (V.const U))
    ⟨i,k _ (p.dense.2.1 i) b⟩
  have a : anchor M c U = l := pick_spec (p:=Machine.Smallest P) t (fun _ s => Machine.Smallest.eq s t)
  rw [(inside_spec _ _).2 j,a]
  split
  · assumption
  exact t.1

theorem restricted (p : Polish M Y d c R) (u : M.sub U Y) (o : OpenIn M Y d U)
    (e : ∃ x, M.mem x U) : Polish M (closure M Y d U) d (insideRow M c U) R := by
  have v : M.sub (closure M Y d U) Y := fun _ h => ((mem_closure _ _ _ _).mp h).1
  have a := p.dist
  constructor
  · refine ⟨(inside_spec _ _).1,fun j => contained p u _ (row_in p u o e j),?_,
      fun x y hx hy => p.dense.2.2.2.1 _ _ (v x hx) (v y hy),
      fun n x y z hx hy hz => p.dense.2.2.2.2 n x y z (v _ hx) (v _ hy) (v _ hz)⟩
    intro x hx n
    obtain ⟨y,hy,w⟩ := ((mem_closure _ _ _ _).mp hx).2 (S n)
    obtain ⟨m,t⟩ := o y (u _ hy) hy
    obtain ⟨j,h⟩ := p.dense.2.2.1 y (u _ hy) (plus m (S n))
    have z := p.dense.2.1 j
    refine ⟨j,?_⟩
    rw [(inside_spec _ _).2 j,ite_eq_left (t _ z (a.antitone (u _ hy) z (leP _ _) h))]
    exact p.dense.2.2.2.2 _ _ _ y (v _ hx) z (u _ hy) w
      (a.flip (u _ hy) z (a.antitone (u _ hy) z (leQ _ _) h))
  · exact ⟨fun n x y hx hy => a.balls n x y (v _ hx) (v _ hy),
      fun x y hx hy => a.finite x y (v _ hx) (v _ hy),
      fun n x y hx hy => a.zero n x y (v _ hx) (v _ hy),
      fun n x hx => a.diag n x (v _ hx),
      fun n b x y hx hy => a.sym n b x y (v _ hx) (v _ hy),
      fun n b k x y hx hy => a.mono n b k x y (v _ hx) (v _ hy),
      fun n b x y hx hy => a.refineCut n b x y (v _ hx) (v _ hy),
      fun n b x y hx hy => a.rounded n b x y (v _ hx) (v _ hy),
      fun n b k x z y hx hz hy => a.triangle n b k x z y (v _ hx) (v _ hz) (v _ hy)⟩
  intro s h f t
  obtain ⟨x,hx,w⟩ := p.complete s h (fun i => v _ (f i)) t
  refine ⟨x,(mem_closure _ _ _ _).mpr ⟨hx,fun n => ?_⟩,w⟩
  obtain ⟨i,g⟩ := w (S n)
  obtain ⟨y,hy,b⟩ := ((mem_closure _ _ _ _).mp (f i)).2 (S n)
  exact ⟨y,hy,p.dense.2.2.2.2 _ _ _ _ hx (u _ hy) (v _ (f i)) (g i (refl _))
    (a.flip (v _ (f i)) (u _ hy) b)⟩
end Category
end IU8101.FO
