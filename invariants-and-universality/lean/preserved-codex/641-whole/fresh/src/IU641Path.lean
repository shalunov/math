import IU641Successor
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}
variable {W P : M.obj}


def choose (F W : M.obj) (n p : N M) :=
  pick 0 (IsFirst (fun q => Sound F q ∧ Next F (val M W n) p q))

theorem choose_step (M : Model.{u}) (F W : M.obj) : Step (choose (M:=M) F W) := by
  intro Δ C n p hn hp
  unfold choose
  apply Num.pick
  unfold IsFirst
  repeat' first | with_reducible apply soundD | with_reducible apply nextD | fo2

def Path (F W P : M.obj) :=
  ∀ n, Next F (val M W n) (val M P n) (val M P (S n))

theorem path_exists (red : Reduction1 M F) (w : Legal M W) : ∃ P, Path F W P := by
  obtain ⟨p,h⟩ := initial M F
  have st : Step (choose (M:=M) F W) := choose_step M F W
  obtain ⟨P,e⟩ := graph_exists (t:=iter p (choose F W))
    (Num.iter (s:=fun _ => choose F W) (Num.const _) (Num.norm (V.root M)) (by apply st <;> fo))
  have g (n : N M) (s : Sound F (val M P n)) :
      Sound F (val M P (S n)) ∧ Next F (val M W n) (val M P n) (val M P (S n)) := by
    obtain ⟨q,u⟩ := first_exists
      (p:=fun q => Sound F q ∧ Next F (val M W n) (val M P n) q)
      (by repeat' first | with_reducible apply soundD | with_reducible apply nextD | fo2)
      (successor red s (w.1 n))
    have eq : val M P (S n) = choose F W n (val M P n) := by rw [e.fun_eq,iter_succ _ st]
    rw [eq,choose,pick_spec u (fun _ t => first_unique t u)]
    exact u.1
  have all (n) : Sound F (val M P n) := by
    apply D.ind (r:=fun n => Sound F (val M P n)) _ _ (fun j ih => (g j ih).1) n
    · apply soundD; fo
    · rw [e.val_eq,iter_zero _ st]; exact h
  exact ⟨P,fun n => (g n (all n)).2⟩

theorem Path.largeK (h : Path F W P) (n : N M) : n ≤ K (val M P n) := by
  apply D.ind (r:=fun n => n ≤ K (val M P n)) _ (zle _) _ n
  · unfold K; fd
  exact fun i a => Sle.mpr (llt a (h i).1)

theorem Path.largeL (h : Path F W P) (n : N M) : n ≤ L (val M P n) := by
  apply D.ind (r:=fun n => n ≤ L (val M P n)) _ (zle _) _ n
  · unfold L; fd
  exact fun i a => Sle.mpr (llt a (h i).2.1)

theorem Path.largeD (h : Path F W P) (n : N M) : n ≤ depth (val M P n) := by
  apply D.ind (r:=fun n => n ≤ depth (val M P n)) _ (zle _) _ n
  · unfold depth; fd
  exact fun i a => Sle.mpr (llt a (h i).2.2.1)

def branch (P : M.obj) (n i : N M) := front (val M P n) (hub (val M P n)) i

theorem branchV (P : M.obj) {i n : Γ → N M} (hn : Num A n) (hi : Num A i) :
    V A (fun a => branch P (n a) (i a)) :=
  frontV (Num.val (V.const P) hn) (hubV (Num.val (V.const P) hn)) hi

theorem branch_mem (P : M.obj) (n i : N M) : M.mem (branch P n i) (grid M) :=
  front_mem _ (hub_mem _).1 _

theorem Path.fixed (h : Path F W P) (hi : i < threeN M) (l : r < n) :
    read M (branch P n i) r.v = read M (branch P (S r) i) r.v := by
  revert l
  apply D.ind (r:=fun n => r < n → read M (branch P n i) r.v =
    read M (branch P (S r) i) r.v) _ (fun v => (lt0 _ v).elim) _ n
  · repeat' first | with_reducible apply branchV | fo2
  intro j a t
  rcases ltS.mp t with rfl|b
  · rfl
  exact ((h j).2.2.2.1 i hi r (tll b (h.largeK j))).symm.trans (a b)

theorem Path.records (h : Path F W P) (low : d < depth (val M P n)) {m : N M} (l : n ≤ m) :
    Record M (sample F (val M P m)) i r d ↔ Record M (sample F (val M P n)) i r d := by
  have mono (j) : n ≤ j → depth (val M P n) ≤ depth (val M P j) := by
    apply D.ind (r:=fun j => n ≤ j → depth (val M P n) ≤ depth (val M P j)) _ _ _ j
    · unfold depth; fd
    · intro u; rw [anti u (zle _)]; exact refl _
    intro t g u
    rcases u with rfl|u
    · exact refl _
    exact ll (g (ltS.mp u)) (le_of_lt (h t).2.2.1)
  revert l
  apply D.ind (r:=fun m => n ≤ m →
    (Record M (sample F (val M P m)) i r d ↔ Record M (sample F (val M P n)) i r d)) _ _ _ m
  · repeat' first | with_reducible apply recordD | with_reducible apply sampleV | fo2
  · intro u; rw [anti u (zle _)]
  intro j g u
  rcases u with rfl|u
  · exact Iff.rfl
  exact ((h j).2.2.2.2.1 i r d (tll low (mono j (ltS.mp u)))).trans (g (ltS.mp u))

end Trio
end IU641.FO
