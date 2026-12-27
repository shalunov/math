import G8111Strategies

/-! Coherent maps of the internal levels recover an internal map on whole strategies. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


def send (G : M.obj) (n : N M) (s : M.obj) :=
  read M (read M G n.v) s

structure Levels (T U : Tree M) (r : Prop) (G : M.obj) : Prop where
  sequence : Exact M M.omega (read M G) G
  maps : ∀ n : N M, Maps M (stock T r n.v) (stock U r n.v) (read M G n.v)
  coherent : ∀ (n : N M) s, Legal T r n.v s → ∀ m, m ≤ n →
    trim U r (send G n s) m = send G m (trim T r s m)

variable {G H : M.obj}

theorem Levels.legal (e : Levels T U r G) (a : Legal T r n.v s) :
    Legal U r n.v (send G n s) :=
  (stock_iff _ _ _ _).mp ((e.maps n).2 s ((stock_iff _ _ _ _).mpr a))

def imageAt (T : Tree M) (r : Prop) (G s : M.obj) (n : N M) :=
  send G n (trim T r s n)

theorem Levels.image (e : Levels T U r G) (a : Strategy T r s) (n : N M) :
    Legal U r n.v (imageAt T r G s n) := e.legal (Legal.trimmed a (down n))

theorem Levels.agree (e : Levels T U r G) (a : Strategy T r s) (l : m ≤ n) :
    trim U r (imageAt T r G s n) m = imageAt T r G s m := by
  unfold imageAt
  rw [e.coherent _ _ (Legal.trimmed a (down _)) _ l,Legal.trim_trim a (down n) l]

def diagonal (T U : Tree M) (r : Prop) (G s f : M.obj) :=
  read M (imageAt T r G s (S (depth U f))) f

def whole (T U : Tree M) (r : Prop) (G s : M.obj) :=
  draw M (turns U r M.omega) (diagonal T U r G s)

theorem diagonalD (T U : Tree M) (r : Prop) (G : M.obj) (v : V C a) (w : V C b) :
    V C (fun z => diagonal T U r G (a z) (b z)) :=
  let l := (depthD U w).s
  (((V.const G).rd l.v).rd (trimD T r v l)).rd w

theorem wholeD (T U : Tree M) (r : Prop) (G : M.obj) (v : V C a) :
    V C (fun z => whole T U r G (a z)) :=
  drawD (F:=fun z => diagonal T U r G (a z)) (V.const _)
    (diagonalD T U r G v.up (V.last _))

theorem whole_exact (T U : Tree M) (r : Prop) (G s : M.obj) :
    Exact M (turns U r M.omega) (diagonal T U r G s) (whole T U r G s) :=
  draw_spec _ (diagonalD T U r G (V.const s) (V.root M))

theorem Levels.whole_legal (e : Levels T U r G) (a : Strategy T r s) :
    Strategy U r (whole T U r G s) := by
  have v := whole_exact T U r G s
  refine ⟨v.maps (fun f h => (e.image a _).1.2 f (here h)),fun f h => ?_⟩
  rw [v.get h]
  exact (e.image a _).2 f (here h)

theorem Levels.readback (e : Levels T U r G) (a : Strategy T r s) (n : N M) :
    trim U r (whole T U r G s) n = send G n (trim T r s n) := by
  apply (Legal.trimmed (e.whole_legal a) (down n)).1.ext (e.image a n).1
  intro f h
  have l : depth U f < n := ((turns_iff _ _ _ _).mp h).2.2
  rw [trim_get _ h,(whole_exact _ _ _ _ _).get (turns_sub U r (down n) f h)]
  unfold diagonal
  rw [← e.agree a (Sle.mpr l),trim_get _ (here h)]

theorem Levels.recover (e : Levels T U r G) (a : Strategy T r s) :
    ∃ t, Strategy U r t ∧ (∀ n, trim U r t n = send G n (trim T r s n)) ∧
      ∀ y, Strategy U r y → (∀ n, trim U r y n = send G n (trim T r s n)) → y = t :=
  ⟨_,e.whole_legal a,e.readback a,fun _ b d =>
    strategy_ext b (e.whole_legal a) fun n => (d n).trans (e.readback a n).symm⟩

theorem Levels.whole_graph (e : Levels T U r G) :
    ∃ H, Maps M (stock T r M.omega) (stock U r M.omega) H ∧
      ∀ s, Strategy T r s → read M H s = whole T U r G s := by
  have v := draw_spec (stock T r M.omega) (wholeD T U r G (V.root M))
  exact ⟨_,v.maps (fun _ a => (stock_iff _ _ _ _).mpr
    (e.whole_legal ((stock_iff _ _ _ _).mp a))),
    fun _ a => v.get ((stock_iff _ _ _ _).mpr a)⟩

theorem Levels.causal (e : Levels T U r G) (a : Strategy T r s) (b : Strategy T r t)
    (l : trim T r s n = trim T r t n) :
    trim U r (whole T U r G s) n = trim U r (whole T U r G t) n := by
  rw [e.readback a,e.readback b,l]

end IU8111DC.TreeGame
