import IU641LocalFO
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


variable {F x : M.obj} {K L : N M}

def StackBound (M : Model.{u}) (F x : M.obj) (K L j b : N M) :=
  ∀ i, i ≤ j → LocalBound M F x b (S (plus K i)) L

theorem stack_bound (h : ∀ i, ∃ b, LocalBound M F x b (S (plus K i)) L) :
    ∃ d, (∀ i, LocalBound M F x (val M d i) (S (plus K i)) L) ∧
      ∀ i j, i ≤ j → val M d i ≤ val M d j := by
  have ex (j) : ∃ b, StackBound M F x K L j b := by
    obtain ⟨b,g⟩ := boundN (p:=fun i a => LocalBound M F x a (S (plus K i)) L)
      (by intro Δ C i a hi ha; apply localD <;> fd) (S j) (fun i _ => h i)
    refine ⟨b,?_⟩
    intro i l y z hy hz u v e
    obtain ⟨a,r,p⟩ := g i (ltS.mpr l)
    exact p y z hy hz (sq_le u r) (sq_le v r) e
  let f (i : N M) := pick 0 (IsFirst (StackBound M F x K L i))
  obtain ⟨d,gd⟩ := graph_exists (t:=f) (by
    unfold f
    apply Num.pick
    unfold IsFirst StackBound
    repeat' first | with_reducible apply localD | fo2)
  have first (j) : IsFirst (StackBound M F x K L j) (val M d j) := by
    obtain ⟨b,g⟩ := first_exists (p:=StackBound M F x K L j)
      (by unfold StackBound; repeat' first | with_reducible apply localD | fo2) (ex j)
    rw [gd.val_eq]
    unfold f
    rw [pick_spec g (fun _ a => first_unique a g)]
    exact g
  refine ⟨d,fun i => (first i).1 i (refl _),?_⟩
  intro i j h
  exact (total _ _).elim id fun e =>
    ((first i).2 _ e (fun n l => (first j).1 _ (ll l h))).elim

def toggled (M : Model.{u}) (x d : M.obj) (i : N M) :=
  pick M.empty fun b => ∀ z, M.mem z b ↔ M.mem z M.omega ∧
    (M.mem z (read M x i.v) ↔ z ≠ (val M d i).v)

theorem altered (M : Model.{u}) (x d : M.obj) :
    ∃ y, M.mem y (grid M) ∧ ∀ i j, digit M y i j ↔ (digit M x i j ↔ j ≠ val M d i) := by
  have e (i : N M) (z : M.obj) : M.mem z (toggled M x d i) ↔ M.mem z M.omega ∧
      (M.mem z (read M x i.v) ↔ z ≠ (val M d i).v) := by
    apply pick_set
    apply sep
    fo
  obtain ⟨y,t⟩ := seq_exists (x:=toggled M x d) (by
    unfold toggled
    apply V.pick (V.const _)
    fo)
  refine ⟨y,(space_spec _ _ _).mpr ⟨fun z => (t z).trans (by simp only [seq_read t]),?_⟩,?_⟩
  · intro i
    rw [seq_read t]
    exact (M.power_spec _ _).mpr fun _ p => ((e _ _).mp p).1
  · intro i j
    rw [digit,seq_read t,e,and_iff_right j.ok,digit]
    exact iff_congr Iff.rfl (not_congr ⟨N.ext,congrArg N.v⟩)

theorem impossible_bounds (f : Reduction1 M F) (hx : M.mem x (grid M))
    (h : ∀ i, ∃ b, LocalBound M F x b (S (plus K i)) L) : False := by
  obtain ⟨d,b,mono⟩ := stack_bound h
  obtain ⟨y,hy,eq⟩ := altered M x d
  let z (n) := splice M x y n
  have near (n j : N M) (l : n ≤ j) : Square M x (z j) (val M d n) := by
    intro i m _ hm
    unfold z digit
    rw [seq_read (splice_seq _ _ _ _)]
    split
    · rfl
    next e =>
      have t := (total j i).elim id (fun q => (e q).elim)
      have u := ne_of_lt (tll hm (mono n i (ll l t)))
      exact ⟨fun q => (eq i m).mpr (iff_of_true q u),fun q => ((eq i m).mp q).mpr u⟩
  have same (n) : TailFrom M L (read M F y) (read M F (z n)) := by
    apply D.ind (r:=fun n => TailFrom M L (read M F y) (read M F (z n))) _ _ _ n
    · unfold TailFrom z
      repeat' first | with_reducible apply spliceV | fo1
    · unfold z; rw [splice0 hx hy]; exact fun _ _ => rfl
    intro j ih
    have g : TailFrom M (S (plus K j)) (z j) (z (S j)) := by
      intro i l
      have k := ll (monoS (leQ K j)) l
      exact (splice_tail _ _ _ _ (ll (le_of_lt (next _)) k)).trans (splice_tail _ _ _ _ k).symm
    exact fun i l => (ih _ l).trans (b j _ _ (splice_grid hx hy _) (splice_grid hx hy _)
      (near _ _ (refl _)) (near _ _ (le_of_lt (next _))) g _ l)
  have out : E1 M (read M F x) (read M F y) := by
    refine ⟨L,?_⟩
    intro i hi
    apply Classical.byContradiction
    intro g
    obtain ⟨j,ne⟩ := real_disagreement (((space_spec _ _ _).mp (f.1.2 _ hx)).2 _)
      (((space_spec _ _ _).mp (f.1.2 _ hy)).2 _) g
    obtain ⟨n,t⟩ := f.2.1 x hx (S (plus i j))
    have p : Square M x (z n) n := by
      intro r m hr _
      unfold z
      rw [digit,digit,seq_read (splice_seq _ _ _ _),ite_eq_left hr]
    have u := t _ (splice_grid hx hy _) p i j (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
    unfold digit at u
    rw [← same n i hi] at u
    exact ne u
  obtain ⟨j,t⟩ := (f.2.2 x y hx hy).mp out
  have v := eq j (val M d j)
  unfold digit at v
  rw [t j (refl _)] at v
  have k := fun a => v.mp a |>.mp a <| rfl
  exact k (v.mpr (iff_of_false k (fun r => r rfl)))

end IU641.FO
