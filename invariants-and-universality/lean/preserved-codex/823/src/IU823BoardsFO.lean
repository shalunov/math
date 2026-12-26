import IU823Runs
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
namespace Boards
variable {x : Real M} {s a b o t : Fn M}

-- Each pair stores the complete unabridged history followed by the current word.
def flipWord (x : Real M) (w : N M) :=
  tab (lo w) (fun i => bx (bit x i) (look w i))
def reply (s : Fn M) (n H m : N M) := s (cp (cp n H) m)
def drive (s : Fn M) (x : Real M) (n u v : N M) :=
  let m := flipWord x (hi v)
  let r := reply s n (lo u) m
  cp (cp (lo u) (cp m r)) (put (put (hi u) m) (lo r))
def duo (s : Fn M) (x : Real M) (n z : N M) :=
  let l := drive s x n (lo z) (hi z)
  cp l (drive s x n (hi z) l)
def state (s : Fn M) (x : Real M) := iter (cp (cp 0 0) (cp 0 0)) (duo s x)
def L (s : Fn M) (x : Real M) (n : N M) := lo (state s x n)
def R (s : Fn M) (x : Real M) (n : N M) := hi (state s x n)

theorem flipComp (hx : Computes o (bit x)) (u : Computes o a) :
    Computes o (fun i => flipWord x (a i)) := by
  apply Computes.tab u.left
  exact (hx.ap Computes.ident.right).bx ((u.ap Computes.ident.left).look Computes.ident.right)

theorem driveComp (hs : Computes o s) (hx : Computes o (bit x))
    (hn : Computes o t) (hu : Computes o a) (hv : Computes o b) :
    Computes o (fun i => drive s x (t i) (a i) (b i)) := by
  have m := flipComp hx hv.right
  have r := hs.ap ((hn.pair hu.left).pair m)
  exact (hu.left.pair (m.pair r)).pair ((hu.right.put m).put r.left)

theorem duoStep (hs : Inside s) (x : Real M) : Step (duo s x) := by
  have m {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} (d : Num A i) :
      Num A (fun a => flipWord x (i a)) := by
    apply Num.tab d.lo
    unfold FnV bit; fw; exact d.up
  have dr {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
      (d : Num A i) (e : Num A j) (f : Num A k) :
      Num A (fun a => drive s x (i a) (j a) (k a)) := by
    have p := m f.hi
    have q := (FnV.fixed hs).call ((d.cp e.lo).cp p)
    exact (e.lo.cp (p.cp q)).cp ((e.hi.put p).put q.lo)
  intro Γ A i j d e
  have z := dr d e.lo e.hi
  exact z.cp (dr d e.hi z)

theorem stateComp (hs : Computes o s) (hx : Computes o (bit x)) :
    Computes o (state s x) := by
  have k := Computes.ident (o:=o)
  have l := driveComp hs hx k.right.left k.right.right.left k.right.right.right
  have r := driveComp hs hx k.right.left k.right.right.right l
  exact Computes.loop (s:=fun _ => duo s x) k (Computes.kon _) (l.pair r)

theorem startL (hs : Inside s) (x : Real M) : L s x 0 = cp 0 0 := by
  rw [L,state,iter_zero _ (duoStep hs x),lo_cp]
theorem startR (hs : Inside s) (x : Real M) : R s x 0 = cp 0 0 := by
  rw [R,state,iter_zero _ (duoStep hs x),hi_cp]
theorem stepL (hs : Inside s) (x : Real M) (n : N M) :
    L s x (S n) = drive s x n (L s x n) (R s x n) := by
  unfold L R state
  rw [iter_succ _ (duoStep hs x)]
  simp only [duo,lo_cp]
theorem stepR (hs : Inside s) (x : Real M) (n : N M) :
    R s x (S n) = drive s x n (R s x n) (L s x (S n)) := by
  rw [stepL hs]; unfold R L state
  rw [iter_succ _ (duoStep hs x)]
  simp only [duo,hi_cp]

def Sync (x : Real M) (u v : N M) :=
  lo u ≤ lo v ∧ ∀ i, i < lo u → bx (look u i) (look v i) = bit x i

theorem syncD (x : Real M) (d : Num A i) (e : Num A j) :
    D A (fun a => Sync x (i a) (j a)) := by
  unfold Sync bit; fw

theorem aligned (x : Real M) (s : Fn M) (n u v : N M) (h : Sync x (hi u) (hi v)) :
    Sync x (hi v) (hi (drive s x n u v)) ∧
    lo (hi v) < lo (hi (drive s x n u v)) := by
  let m := flipWord x (hi v)
  let r := reply s n (lo u) m
  let w := put (hi u) m
  have sm : lo m = lo (hi v) := lo_tab _ _
  have le : lo (hi v) ≤ lo w := by
    rw [show w = put (hi u) m from rfl,size_put,stop,sm]
    split
    · exact refl _
    next p =>
      rcases h.1 with e|e
      · rw [e]; exact .inr (next _)
      · exact False.elim (p e)
  have e : hi (drive s x n u v) = put w (lo r) := hi_cp _ _
  rw [e]
  have gt := llt le (grow w (lo r))
  refine ⟨⟨.inr gt,fun i hi0 => ?_⟩,gt⟩
  rw [← (prePut w (lo r)).2 i (tll hi0 le)]
  rw [look_put (w:=hi u) (t:=m) (tll hi0 le)]
  split
  next h' => rw [bxc,h.2 _ h']
  next =>
    have g : Inside (fun j => bx (bit x j) (look (hi v) j)) :=
      graph_exists (by unfold bit; fw)
    have k : look m i = bx (bit x i) (look (hi v) i) := look_tab g hi0
    rw [k,bxc,bxlaw,bit_bool]

theorem sync (hs : Computes (bit x) s) (n : N M) : Sync x (hi (L s x n)) (hi (R s x n)) := by
  have u := stateComp hs (Computes.self (bitIn x))
  have hl : Inside (L s x) := u.left.1
  have hr : Inside (R s x) := u.right.1
  apply D.ind (r:=fun i => Sync x (hi (L s x i)) (hi (R s x i))) _ _ _ n
  · rw [← hl.graph.fun_eq,← hr.graph.fun_eq]
    apply syncD <;> fd
  · rw [startL hs.1,startR hs.1,hi_cp]
    exact ⟨refl _,fun i h => (lt0 i (lo_zero ▸ h)).elim⟩
  intro i ih
  have g : Sync x (hi (R s x i)) (hi (L s x (S i))) := by
    rw [stepL hs.1]; exact (aligned x s i _ _ ih).1
  rw [stepR hs.1]; exact (aligned x s i _ _ g).1

end Boards
end IU823FO
