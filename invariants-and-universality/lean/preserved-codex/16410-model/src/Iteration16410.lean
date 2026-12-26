import InternalMaps16410

/-! Recursion on internal ω as the least relation containing the initial
pair and closed under the step. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable (M : ZFCModel.{u})

def Runs (f u a : M.obj) : Prop :=
  M.atPair u M.empty a ∧ ∀ n x y m, M.atPair u n x → M.atPair f x y →
    m = M.succ n → M.atPair u m y

theorem iterate {A f a : M.obj} (hf : M.Map f A A) (ha : M.mem a A) :
    ∃ u, M.Map u M.omega A ∧ M.Runs f u a := by
  obtain ⟨u,hu⟩ := M.relate M.omega A (push M.empty (push a (M.env f)))
    (fun s => ∀ R, (M.atPair R (s 2) (s 3) ∧
      ∀ n x y m, M.atPair R n x → M.atPair (s 4) x y →
        m = M.succ n → M.atPair R m y) → M.atPair R (s 0) (s 1)) (by sets16410)
  change M.Rel M.omega A u (fun n x => ∀ R, M.Runs f R a → M.atPair R n x) at hu
  have dom (n x) (e : M.atPair u n x) : M.mem n M.omega ∧ M.mem x A := by
    obtain ⟨m,y,hm,hy,eq⟩ := hu.1 _ e
    obtain ⟨em,ey⟩ := ordered_inj (M := M) eq
    subst m y
    exact ⟨hm,hy⟩
  have run : M.Runs f u a := by
    refine ⟨(hu.2 _ _ M.laws.infinity.1.1 ha).mpr (fun _ h => h.1),?_⟩
    rintro n x y _ h e rfl
    obtain ⟨hn,hx⟩ := dom _ _ h
    exact (hu.2 _ _ (M.laws.infinity.1.2 _ hn) (pair_domain hf e).2).mpr
      fun R hr => hr.2 n x y _ ((hu.2 _ _ hn hx).mp h R hr) e rfl
  let step (n y : M.obj) := (n = M.empty ∧ y = a) ∨
      ∃ m x, n = M.succ m ∧ M.atPair u m x ∧ M.atPair f x y
  obtain ⟨v,hv⟩ := M.relate M.omega A (push M.empty (push a (push u (M.env f))))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ ∃ m x, s 0 = M.succ m ∧
      M.atPair (s 4) m x ∧ M.atPair (s 5) x (s 1)) (by sets16410)
  change M.Rel M.omega A v step at hv
  have rv : M.Runs f v a := by
    refine ⟨(hv.2 _ _ M.laws.infinity.1.1 ha).mpr (.inl ⟨rfl,rfl⟩),?_⟩
    rintro n x y _ h e rfl
    obtain ⟨i,j,hi,hj,eq⟩ := hv.1 _ h
    obtain ⟨ei,ej⟩ := ordered_inj (M := M) eq
    subst i j
    refine (hv.2 _ _ (M.laws.infinity.1.2 _ hi) (pair_domain hf e).2).mpr
      (.inr ⟨n,x,rfl,?_,e⟩)
    rcases (hv.2 _ _ hi hj).mp h with ⟨rfl,rfl⟩|⟨m,z,rfl,b,c⟩
    · exact run.1
    · exact run.2 m z _ _ b c rfl
  have desc (n y) (hy : M.atPair u n y) : step n y := by
    obtain ⟨hn,hy'⟩ := dom _ _ hy
    exact (hv.2 _ _ hn hy').mp ((hu.2 _ _ hn hy').mp hy v rv)
  let total (n : M.obj) := ∃ x, M.atPair u n x ∧ ∀ y, M.atPair u n y → y = x
  have ht : ∀ n, M.mem n M.omega → total n := by
    refine M.induct (M.env u) (fun s => ∃ x, M.atPair (s 1) (s 0) x ∧
      ∀ y, M.atPair (s 1) (s 0) y → y = x) (by sets16410) ?_ ?_
    · refine ⟨a,run.1,?_⟩
      intro y hy
      rcases desc _ _ hy with ⟨_,e⟩|⟨m,_,e,_⟩
      · exact e
      · exact (M.succ_ne m e.symm).elim
    · intro n hn ih
      change total n at ih
      change total (M.succ n)
      obtain ⟨x,hx,uniq⟩ := ih
      have e := (hf.2 _ (dom _ _ hx).2).2
      refine ⟨_,run.2 _ _ _ _ hx e rfl,?_⟩
      intro y hy
      rcases desc _ _ hy with ⟨h,_⟩|⟨m,z,h,b,c⟩
      · exact (M.succ_ne n h).elim
      · have eq := M.succ_inj hn (dom _ _ b).1 h
        subst m
        rw [uniq _ b] at c
        exact (map_at hf c).symm
  refine ⟨u, (Rel.map (P := M.atPair u) ⟨hu.1,fun _ _ _ _ => Iff.rfl⟩ ?_).1,run⟩
  intro n hn
  obtain ⟨x,hx,uniq⟩ := ht n hn
  exact ⟨x,(dom _ _ hx).2,hx,fun z _ => uniq z⟩

theorem run_eval {A f a u : M.obj} (hf : M.Map f A A) (hu : M.Map u M.omega A)
    (hr : M.Runs f u a) (n : M.obj) (hn : M.mem n M.omega) :
    M.app u (M.succ n) = M.app f (M.app u n) :=
  map_at hu (hr.2 n _ _ _ (hu.2 _ hn).2 (hf.2 _ (hu.2 _ hn).1).2 rfl)

end IU16410.ZFCModel
