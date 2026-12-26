import IU622Arity
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def act (m w v : N M) := tab (S m) (fun i => put (look w i) (look v i))
def blank (m : N M) := tab (S m) (fun _ => 0)

theorem numAct (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun v => act (i v) (j v) (k v)) := by
  unfold act
  apply Num.tab a.s
  unfold FnV
  fw

theorem numBlank (a : Num A i) : Num A (fun v => blank (i v)) := by
  apply Num.tab a.s
  unfold FnV
  fo

theorem act_i {m i : N M} (w v : N M) (hi : i < S m) :
    look (act m w v) i = put (look w i) (look v i) :=
  look_tab (a:=fun k => put (look w k) (look v k)) (graph_exists (by fw)) hi

theorem blank_i {m i : N M} (hi : i < S m) : look (blank m) i = 0 :=
  look_tab (a:=fun _ => 0) (graph_exists (by fo)) hi

theorem fits_pre {x : M.obj} {w v : N M} (h : Fits M x v) (q : Pre w v) : Fits M x w := by
  intro k hk
  rw [q.2 _ hk]
  exact h k (tll hk q.1)

theorem rect_back {m a b : N M} {x y : M.obj} (h : Rect M m x y (act m a b)) :
    Rect M m x y a := by
  constructor
  · intro i hi
    have e := h.1 i hi
    rw [act_i _ _ (ltS.mpr (.inr hi))] at e
    exact fits_pre e (prePut _ _)
  · have e := h.2
    rw [act_i _ _ (next _)] at e
    exact fits_pre e (prePut _ _)

theorem fits_merge {x : M.obj} {a v z : N M} (h : Fits M x a)
    (hv : Fits M x (put v (put (put a v) z))) : Fits M x (put (put a v) z) := by
  intro k hk
  by_cases ka : k < lo a
  · rw [← ((prePut a v).trans (prePut _ z)).2 _ ka]
    exact h _ ka
  have vk : lo (put (put a v) z) ≤ lo (put v (put (put a v) z)) := by
    rw [size_put v (put (put a v) z),stop]; split
    · exact refl _
    · next q => exact ll ((total _ _).resolve_right q) (.inr (next _))
  have h' := tll hk vk
  rw [hv _ h',look_put h']
  split
  · next k' =>
      have u : k < lo (put a v) := by
        rw [size_put,stop]; split
        · exact k'
        · next q => exact (ka (tll k' ((total _ _).resolve_right q))).elim
      rw [← (prePut (put a v) z).2 _ u,look_put u,ite_eq_right ka]
  · rfl

theorem rect_merge {m a v z : N M} {x y : M.obj}
    (h : Rect M m x y a) (g : Rect M m x y (act m v (act m (act m a v) z))) :
    Rect M m x y (act m (act m a v) z) := by
  constructor
  · intro i hi
    have e := g.1 i hi
    have k := ltS.mpr (le_of_lt hi)
    simp only [act_i _ _ k] at e ⊢
    exact fits_merge (h.1 i hi) e
  · have e := g.2
    simp only [act_i _ _ (next m)] at e ⊢
    exact fits_merge h.2 e

def play (m : N M) (p q : Fn M) :=
  iter (blank m) (fun n w => act m (act m w (p n)) (q n))

theorem play_step (m : N M) {p q : Fn M} (h : Inside p) (g : Inside q) :
    Step (fun n w => act m (act m w (p n)) (q n)) :=
  fun a b => numAct (Num.const _) (numAct (Num.const _) b ((FnV.fixed h).call a)) ((FnV.fixed g).call a)

theorem play_s (m : N M) {p q : Fn M} (h : Inside p) (g : Inside q) (n : N M) :
    play m p q (S n) = act m (act m (play m p q n) (p n)) (q n) :=
  iter_succ _ (play_step m h g) _

theorem numPlay (hm : Num A i) (p : V A f) (q : V A g) (a : Num A j) :
    Num A (fun v => play (i v) (val M (f v)) (val M (g v)) (j v)) := by
  unfold play
  apply Num.iter (numBlank hm) a
  repeat' first | with_reducible apply numAct | fo1

theorem size_play {p q : Fn M} (h : Inside p) (g : Inside q)
    {m i : N M} (hi : i < S m) (n : N M) : n ≤ lo (look (play m p q n) i) := by
  apply D.ind (r:=fun k => k ≤ lo (look (play m p q k) i)) _ (zle _) _ n
  · obtain ⟨_,rfl⟩ := h.repr
    obtain ⟨_,rfl⟩ := g.repr
    repeat' first | with_reducible apply numPlay | fo7
  · intro j ih
    rw [play_s m h g,act_i _ _ hi,act_i _ _ hi]
    exact Sle.mpr (llt ih (trans (grow _ _) (grow _ _)))

def Chosen (M : Model.{u}) (C : M.obj) (m : N M) (x y : M.obj) :=
  (native M).Map x m.v C ∧ M.mem y C
def Yields (M : Model.{u}) (m : N M) (p q : Fn M) (x y : M.obj) :=
  ∀ n, Rect M m x y (play m p q n)

theorem yields_unique {C : M.obj} (hc : CantorDomain M C) {m : N M} {p q : Fn M}
    (h : Inside p) (g : Inside q) {x y x' y' : M.obj}
    (a : Chosen M C m x y) (b : Chosen M C m x' y')
    (u : Yields M m p q x y) (v : Yields M m p q x' y') : x = x' ∧ y = y' := by
  constructor
  · apply IU622.map_ext (zf M) a.1 b.1
    intro z hz
    let i : N M := ⟨z,IU622.nat_sub (zf M) _ m.ok _ hz⟩
    have hi : i < m := hz
    apply val_ext ((hc _).mp (a.1.2 _ hz).1) ((hc _).mp (b.1.2 _ hz).1)
    intro k
    have hk := tll (next k) (size_play h g (ltS.mpr (le_of_lt hi)) (S k))
    exact ((u _).1 i hi k hk).trans ((v _).1 i hi k hk).symm
  · apply val_ext ((hc _).mp a.2) ((hc _).mp b.2)
    intro k
    have hk := tll (next k) (size_play h g (next m) (S k))
    exact ((u _).2 k hk).trans ((v _).2 k hk).symm

/-- Banach–Mazur payoff on the actual finite-power graph. -/
def Target (M : Model.{u}) (C G z : M.obj) (m : N M) (p q : Fn M) :=
  ∃ x y, Chosen M C m x y ∧ Yields M m p q x y ∧ IU622F.fiber M G z x y

theorem target_d (C G z : M.obj) (m : N M) : D (base M) (PlayPred M (Target M C G z m)) := by
  unfold PlayPred Target Chosen Yields fiber Sets.atPair
  repeat' first | with_reducible apply map_d | with_reducible apply rect_d |
    with_reducible apply numPlay | fo7

end IU622F
