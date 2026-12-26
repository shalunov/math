import Selection16410

/-! Cantor–Schröder–Bernstein in every public ZFCModel. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A B : M.obj}

/-- Intersect all internally closed sets containing the complement of range g.
Removing a single point witnesses the predecessor rule, without external induction. -/
theorem antisymm (h : M.AtMost A B) (k : M.AtMost B A) : M.Equinum A B := by
  obtain ⟨f,hf,i⟩ := h
  obtain ⟨g,hg,j⟩ := k
  let closed (U : M.obj) := (∀ x, M.mem x A → (¬∃ y, M.atPair g y x) → M.mem x U) ∧
    (∀ x y z, M.mem x U → M.atPair f x y → M.atPair g y z → M.mem z U)
  obtain ⟨X,hX⟩ := M.cut A (push A (push f (M.env g)))
    (fun s => ∀ U, ((∀ x, M.mem x (s 1) → (¬∃ y, M.atPair (s 3) y x) → M.mem x U) ∧
      (∀ x y z, M.mem x U → M.atPair (s 2) x y → M.atPair (s 3) y z → M.mem z U)) →
      M.mem (s 0) U) (by int16410)
  change ∀ x, M.mem x X ↔ M.mem x A ∧ ∀ U, closed U → M.mem x U at hX
  have cl : closed X := by
    constructor
    · intro x hx n
      exact (hX _).mpr ⟨hx, fun _ hu => hu.1 x hx n⟩
    · intro x y z hx hy hz
      exact (hX _).mpr ⟨(pair_domain hg hz).2,
        fun U hu => hu.2 _ _ _ (((hX _).mp hx).2 U hu) hy hz⟩
  obtain ⟨r,hr⟩ := M.relate A B (push X (push f (M.env g)))
    (fun s => (M.mem (s 0) (s 2) ∧ M.atPair (s 3) (s 0) (s 1)) ∨
      (¬M.mem (s 0) (s 2) ∧ M.atPair (s 4) (s 1) (s 0))) (by int16410)
  change M.Rel A B r (fun x y => (M.mem x X ∧ M.atPair f x y) ∨
    (¬M.mem x X ∧ M.atPair g y x)) at hr
  obtain ⟨d,hd,he⟩ := select hr (fun x hx => by
    by_cases hx' : M.mem x X
    · exact ⟨_,(hf.2 _ hx).1,.inl ⟨hx',(hf.2 _ hx).2⟩⟩
    · have t : ∃ y, M.atPair g y x := Classical.byContradiction fun n => hx' (cl.1 _ hx n)
      obtain ⟨y,hy⟩ := t
      exact ⟨y,(pair_domain hg hy).1,.inr ⟨hx',hy⟩⟩)
  have first (x) (hx : M.mem x A) (u : M.mem x X) : M.atPair f x (M.app d x) :=
    (he x hx).elim And.right fun e => (e.1 u).elim
  have last (x) (hx : M.mem x A) (u : ¬M.mem x X) : M.atPair g (M.app d x) x :=
    (he x hx).elim (fun e => (u e.1).elim) And.right
  refine ⟨d,hd,?_,?_⟩
  · intro x z hx hz e
    rcases he x hx with ⟨u,a⟩|⟨u,a⟩ <;> rw [e] at a <;>
      rcases he z hz with ⟨v,b⟩|⟨v,b⟩
    · exact i _ _ hx hz ((map_at hf a).trans (map_at hf b).symm)
    · exact (v (cl.2 _ _ _ u a b)).elim
    · exact (u (cl.2 _ _ _ v b a)).elim
    · exact (map_at hg a).symm.trans (map_at hg b)
  · intro y hy
    obtain ⟨hz,hp⟩ := hg.2 y hy
    by_cases t : M.mem (M.app g y) X
    · apply Classical.byContradiction
      intro no
      obtain ⟨U,hU⟩ := M.cut X (M.env (M.app g y)) (fun s => s 0 ≠ s 1) (by
        unfold Ne; int16410)
      change ∀ x, M.mem x U ↔ M.mem x X ∧ x ≠ M.app g y at hU
      have hu : closed U := by
        constructor
        · intro x hx n
          exact (hU x).mpr ⟨cl.1 _ hx n,fun e => n ⟨y,e.symm ▸ hp⟩⟩
        · intro x b c hx hb hc
          have u := ((hU _).mp hx).1
          refine (hU c).mpr ⟨cl.2 _ _ _ u hb hc,?_⟩
          intro e
          have hxa := ((hX x).mp u).1
          exact no ⟨x,hxa, (map_at hf (first x hxa u)).symm.trans ((map_at hf hb).trans
            (j _ _ (pair_domain hg hc).1 hy ((map_at hg hc).trans e)))⟩
      exact ((hU _).mp (((hX _).mp t).2 U hu)).2 rfl
    · exact ⟨_,hz,j _ _ (hd.2 _ hz).1 hy (map_at hg (last _ hz t))⟩

theorem comparison (M : ZFCModel.{u}) (a b r d : M.obj)
    (hr : M.Map r a b) (hi : M.InjOn r a)
    (hd : M.Map d a b) (ho : M.Onto d a b) : M.Equinum b a := by
  obtain ⟨z,hz⟩ := M.relate b a (M.env d) (fun s => M.atPair (s 2) (s 1) (s 0)) (by int16410)
  refine antisymm (disjoint_codes hz ?_ ?_) ⟨r,hr,hi⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := ho _ hy
    exact ⟨x,hx,(hd.2 _ hx).2⟩
  · intro x y z _ _ _ h k
    exact (map_at hd h).symm.trans (map_at hd k)

end IU16410.ZFCModel
