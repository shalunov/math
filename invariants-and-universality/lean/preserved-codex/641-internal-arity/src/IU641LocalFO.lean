import IU641GridBaire
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


variable {x y z F : M.obj} {a b : N M}
theorem sq_self (M : Model.{u}) (x : M.obj) (a : N M) : Square M x x a := fun _ _ _ _ => Iff.rfl
theorem sq_rev (e : Square M x y a) : Square M y x a := fun _ _ l u => (e _ _ l u).symm
theorem sq_chain (e : Square M x y a) (t : Square M y z a) : Square M x z a :=
  fun _ _ l u => (e _ _ l u).trans (t _ _ l u)
theorem sq_le (e : Square M x y b) (h : a ≤ b) : Square M x y a :=
  fun _ _ l u => e _ _ (tll l h) (tll u h)

def LocalBound (M : Model.{u}) (F x : M.obj) (a k l : N M) :=
  ∀ y z, M.mem y (grid M) → M.mem z (grid M) → Square M x y a → Square M x z a →
    TailFrom M k y z → TailFrom M l (read M F y) (read M F z)

theorem localD (F : M.obj) {x : Γ → M.obj} {a k l : Γ → N M} (hx : V A x)
    (ha : Num A a) (hk : Num A k) (hl : Num A l) :
    D A (fun i => LocalBound M F (x i) (a i) (k i) (l i)) := by
  unfold LocalBound Square TailFrom digit; fo

theorem spliceV {x y : Γ → M.obj} {k : Γ → N M} (hx : V A x) (hy : V A y) (hk : Num A k) :
    V A (fun a => splice M (x a) (y a) (k a)) := by
  unfold splice
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply V.ite | fo1

theorem splice_sq (x : M.obj) {k : N M} (e : Square M y z a) :
    Square M (splice M x y k) (splice M x z k) a := by
  intro i j l u
  rw [digit,digit,seq_read (splice_seq _ _ _ _),seq_read (splice_seq _ _ _ _)]
  split
  · rfl
  · exact e i j l u

theorem splice_tail (x y : M.obj) (k : N M) :
    TailFrom M k (splice M x y k) y := by
  intro i l
  rw [seq_read (splice_seq _ _ _ _),ite_eq_right (nlt l)]

theorem splice_agree (x : M.obj) (hy : M.mem y (grid M)) (hz : M.mem z (grid M))
    (hx : M.mem x (grid M)) {k : N M} (t : TailFrom M k y z) :
    splice M x y k = splice M x z k := by
  apply grid_ext (splice_grid hx hy k) (splice_grid hx hz k)
  intro j
  rw [seq_read (splice_seq _ _ _ _),seq_read (splice_seq _ _ _ _)]
  split
  · rfl
  next n => rw [t j ((total _ _).elim id (fun a => (n a).elim))]

theorem split_open (h : Reduction1 M F) (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    {k l : N M} (ne : ¬ TailFrom M l (read M F (splice M x y k)) (read M F y)) :
    ∃ b, ∀ z, M.mem z (grid M) → Square M y z b →
      ¬ TailFrom M l (read M F (splice M x z k)) (read M F z) := by
  have ex : ∃ i, l ≤ i ∧ read M (read M F (splice M x y k)) i.v ≠ read M (read M F y) i.v :=
    Classical.byContradiction fun g => ne fun i u => Classical.byContradiction fun e => g ⟨i,u,e⟩
  obtain ⟨i,u,e⟩ := ex
  have m := splice_grid hx hy k
  obtain ⟨j,q⟩ := real_disagreement (((space_spec _ _ _).mp (h.1.2 _ m)).2 _)
    (((space_spec _ _ _).mp (h.1.2 _ hy)).2 _) e
  let n := S (plus i j)
  obtain ⟨a,s⟩ := h.2.1 _ m n
  obtain ⟨b,t⟩ := h.2.1 _ hy n
  refine ⟨plus a b,?_⟩
  intro z hz p f
  have g := s _ (splice_grid hx hz k) (splice_sq _ (sq_le p (leP _ _))) i j
    (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
  have r := t _ hz (sq_le p (leQ _ _)) i j (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
  unfold digit at g r
  rw [f _ u] at g
  exact q (g.trans r.symm)

theorem some_bound (h : Reduction1 M F) (hx : M.mem x (grid M)) (a k : N M) :
    ∃ z b l, M.mem z (grid M) ∧ Square M x z a ∧ a ≤ b ∧ LocalBound M F z b k l := by
  apply Classical.byContradiction
  intro no
  let p (l : N M) (y : M.obj) := ¬ TailFrom M l (read M F (splice M x y k)) (read M F y)
  have d : DefTest M p := by
    intro Δ C i y hi hy
    unfold p TailFrom
    repeat' first | with_reducible apply spliceV | fo1
  have dense (l : N M) (y) (hy : M.mem y (grid M)) (t : Square M x y a) (m : N M) :
      ∃ z b, M.mem z (grid M) ∧ Square M y z m ∧ ∀ u, M.mem u (grid M) → Square M z u b → p l u := by
    have ex : ∃ z, M.mem z (grid M) ∧ Square M y z (plus a m) ∧ p l z := by
      apply Classical.byContradiction
      intro f
      have eq (z) (hz : M.mem z (grid M)) (g : Square M y z (plus a m)) :
          TailFrom M l (read M F (splice M x z k)) (read M F z) :=
        Classical.byContradiction fun e => f ⟨_,hz,g,e⟩
      refine no ⟨y,plus a m,l,hy,t,leP _ _,?_⟩
      intro u v hu hv gu gv e i hi
      have r := eq u hu gu i hi
      rw [splice_agree x hu hv hx e] at r
      exact r.symm.trans (eq v hv gv i hi)
    obtain ⟨z,hz,g,v⟩ := ex
    obtain ⟨b,r⟩ := split_open h hx hz v
    exact ⟨_,b,hz,sq_le g (leQ _ _),r⟩
  obtain ⟨y,hy,_,e⟩ := grid_baire d hx a dense
  obtain ⟨l,u⟩ := (h.2.2 _ _ (splice_grid hx hy k) hy).mpr ⟨k,splice_tail x y k⟩
  exact e l u

end IU641.FO
