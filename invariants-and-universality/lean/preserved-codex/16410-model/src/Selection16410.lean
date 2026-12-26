import Separation16410

/-! Internal choice of witnesses and counting by disjoint codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A B C r : M.obj}

theorem nonempty_set {X y : M.obj} (hy : M.mem y X) : X ≠ M.empty := by
  intro h
  rw [h] at hy
  exact M.laws.empty_spec _ hy

theorem pair_domain {x y : M.obj} (hr : M.Map r A B) (h : M.atPair r x y) :
    M.mem x A ∧ M.mem y B := by
  obtain ⟨a,ha,e⟩ := hr.1 _ h
  obtain ⟨hx,hy⟩ := ordered_inj (M := M) e
  subst a y
  exact ⟨ha,(hr.2 _ ha).1⟩

/-- The minimum is taken in an internal ordinal, using foundation on the
internal image of the fiber. This works even for ill-founded models. -/
theorem select {P : M.obj → M.obj → Prop} (hr : M.Rel A B r P)
    (h : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ P x y) :
    ∃ f, M.Map f A B ∧ ∀ x, M.mem x A → P x (M.app f x) := by
  obtain ⟨α,ho,g,hg,inj,_⟩ := M.laws.choice B
  obtain ⟨f,hf⟩ := M.relate A B (push r (M.env g))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∧
      ∃ j, M.atPair (s 3) (s 1) j ∧ ∀ z i, M.atPair (s 2) (s 0) z →
        M.atPair (s 3) z i → ¬M.mem i j) (by int16410)
  let Q (x y : M.obj) := M.atPair r x y ∧ ∃ j, M.atPair g y j ∧
    ∀ z i, M.atPair r x z → M.atPair g z i → ¬M.mem i j
  change M.Rel A B f Q at hf
  have uniq (x y z) (hy : M.mem y B) (hz : M.mem z B) (ey : Q x y) (ez : Q x z) : z = y := by
    obtain ⟨a,j,e,l⟩ := ey
    obtain ⟨b,i,d,k⟩ := ez
    have e1 := map_at hg e
    have e2 := map_at hg d
    subst i j
    rcases ho.2.2 _ _ (hg.2 z hz).1 (hg.2 y hy).1 with t|t|t
    · exact inj _ _ hz hy t
    · exact (l _ _ b d t).elim
    · exact (k _ _ a e t).elim
  suffices hh : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ Q x y by
    obtain ⟨hm,ht⟩ := hf.map (fun x hx => by
      obtain ⟨y,hy,e⟩ := hh x hx
      exact ⟨y,hy,e,fun z hz => uniq _ _ _ hy hz e⟩)
    exact ⟨f,hm,fun x hx => (hr.2 x _ hx (hm.2 _ hx).1).mp (ht x hx).1⟩
  intro x hx
  obtain ⟨Y,hY⟩ := M.cut α (push r (push x (M.env g)))
    (fun s => ∃ z, M.atPair (s 1) (s 2) z ∧ M.atPair (s 3) z (s 0)) (by int16410)
  obtain ⟨b,hb,e⟩ := h x hx
  have hn : M.mem (M.app g b) Y :=
    (hY _).mpr ⟨(hg.2 _ hb).1,b,(hr.2 _ _ hx hb).mpr e,(hg.2 _ hb).2⟩
  obtain ⟨j,hj,least⟩ := M.laws.foundation _ (nonempty_set hn)
  obtain ⟨ha,y,hr',hy⟩ := (hY _).mp hj
  refine ⟨y,(pair_domain hg hy).1,hr',j,hy,?_⟩
  intro z i hrz hzi hij
  exact least _ hij ((hY _).mpr ⟨ho.1 _ ha i hij,z,hrz,hzi⟩)

theorem disjoint_codes {P : M.obj → M.obj → Prop} (hr : M.Rel A B r P)
    (h : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ P x y)
    (uniq : ∀ x z y, M.mem x A → M.mem z A → M.mem y B → P x y → P z y → x = z) :
    M.AtMost A B := by
  obtain ⟨f,hf,hp⟩ := select hr h
  refine ⟨f,hf,?_⟩
  intro x z hx hz e
  exact uniq _ _ _ hx hz (hf.2 x hx).1 (hp x hx) (e.symm ▸ hp z hz)

theorem inverse {f : M.obj} (hf : M.Map f A B) (hi : M.InjOn f A) (ho : M.Onto f A B) :
    ∃ g, M.Map g B A ∧ M.InjOn g B ∧ M.Onto g B A ∧
      ∀ x, M.mem x A → M.app g (M.app f x) = x := by
  obtain ⟨r,h⟩ := M.relate B A (M.env f) (fun s => M.atPair (s 2) (s 1) (s 0)) (by int16410)
  obtain ⟨g,hg,he⟩ := select h (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := ho y hy
    exact ⟨x,hx,(hf.2 _ hx).2⟩)
  have right (y) (hy : M.mem y B) : M.app f (M.app g y) = y := map_at hf (he y hy)
  have left (x) (hx : M.mem x A) : M.app g (M.app f x) = x :=
    hi _ _ (hg.2 _ (hf.2 _ hx).1).1 hx (right _ (hf.2 _ hx).1)
  refine ⟨g,hg,?_,fun x hx => ⟨_,(hf.2 _ hx).1,left _ hx⟩,left⟩
  intro x y hx hy e
  exact (right x hx).symm.trans ((congrArg (M.app f) e).trans (right y hy))

theorem trans (h1 : M.AtMost A B) (h2 : M.AtMost B C) : M.AtMost A C := by
  obtain ⟨f,hf,i⟩ := h1
  obtain ⟨g,hg,j⟩ := h2
  obtain ⟨r,h⟩ := M.relate A C (push f (M.env g))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) y (s 1)) (by int16410)
  obtain ⟨d,hd,he⟩ := select h fun x hx => ⟨_,(hg.2 _ (hf.2 _ hx).1).1,
    _,(hf.2 _ hx).2,(hg.2 _ (hf.2 _ hx).1).2⟩
  have eval (x) (hx : M.mem x A) : M.app g (M.app f x) = M.app d x := by
    obtain ⟨y,hy,e⟩ := he x hx
    exact (congrArg (M.app g) (map_at hf hy)).trans (map_at hg e)
  exact ⟨d,hd,fun x y hx hy e => i _ _ hx hy (j _ _ (hf.2 _ hx).1 (hf.2 _ hy).1
    ((eval x hx).trans (e.trans (eval y hy).symm)))⟩

end IU16410.ZFCModel
