import IU13BGmTree

/-! The two ingredients of the complement of WF. Failure of validity is
open on Cantor space. The branch relation is closed on Cantor × Baire. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {F d W P t A b b' Y f : M.obj}

theorem invalid (h : ¬valid M F d x) :
    ∃ s t i j, M.mem s F ∧ M.mem t F ∧ M.sub s t ∧ M.atPair d s i ∧ M.atPair d t j ∧
      M.mem j x ∧ ¬M.mem i x := by
  apply Classical.byContradiction
  intro q
  apply h
  intro s t i j hs ht p u v w
  exact Classical.byContradiction (fun l => q ⟨s,t,i,j,hs,ht,p,u,v,w,l⟩)

theorem invalid_open (k : M.Map d F M.omega) :
    ∃ U, CantorOpen M U ∧ ∀ x, M.mem x U ↔ real M x ∧ ¬valid M F d x := by
  obtain ⟨U,q⟩ := M.cut (M.power M.omega) (push F (M.env d))
    (fun s => ¬valid M (s 1) (s 2) (s 0)) (by unfold valid; sets16410)
  change ∀ x, M.mem x U ↔ real M x ∧ ¬valid M F d x at q
  refine ⟨U,⟨fun _ h => ((q _).mp h).1,?_⟩,q⟩
  intro x hx
  obtain ⟨s,t,i,j,hs,ht,p,u,v,w,l⟩ := invalid ((q x).mp hx).2
  obtain ⟨n,hn,a,c⟩ := two_lengths (M.laws.infinity.1.2 _ (pair_domain k u).2)
    (M.laws.infinity.1.2 _ (pair_domain k v).2)
  refine ⟨n,hn,?_⟩
  intro y hy r
  refine (q _).mpr ⟨hy,?_⟩
  intro z
  exact l ((r i (a _ ((M.mem_succ _ _).mpr (.inr rfl)))).mpr
    (z s t i j hs ht p u v ((r j (c _ ((M.mem_succ _ _).mpr (.inr rfl)))).mp w)))

def extendsAt (M : ZFCModel.{u}) (n b b' : M.obj) :=
  ∀ i, M.mem i n → M.app b i = M.app b' i

theorem prefix_unique {s s' : M.obj} (q : M.Map b M.omega M.omega)
    (q' : M.Map b' M.omega M.omega) (p : M.Map s n M.omega)
    (p' : M.Map s' n M.omega) (h : M.sub s b) (h' : M.sub s' b')
    (l : extendsAt M n b b') : s = s' := by
  apply map_eq p p'
  intro i hi
  exact (map_at q (h _ (p.2 _ hi).2)).symm.trans
    ((l i hi).trans (map_at q' (h' _ (p'.2 _ hi).2)))

theorem branch_closed (w : words M F) (k : M.Map d F M.omega)
    (q : M.Map b M.omega M.omega) (bad : ¬ followsTree M M.omega d x b) :
    ∃ n i, M.mem n M.omega ∧ M.mem i M.omega ∧ ∀ y b', same M i x y →
      M.Map b' M.omega M.omega → extendsAt M n b b' → ¬followsTree M M.omega d y b' := by
  have t : ∃ n, M.mem n M.omega ∧
      ¬∃ s i, M.Map s n M.omega ∧ M.sub s b ∧ M.atPair d s i ∧ M.mem i x := by
    apply Classical.byContradiction
    intro l
    exact bad (fun n hn => Classical.byContradiction fun e => l ⟨n,hn,e⟩)
  obtain ⟨n,hn,l⟩ := t
  obtain ⟨s,p,h⟩ := restrict_map q (M.omega_ord.1 _ hn)
  obtain ⟨hi,a⟩ := k.2 s ((w _).mpr ⟨n,hn,p⟩)
  refine ⟨n,_,hn,M.laws.infinity.1.2 _ hi,?_⟩
  intro y b' e q' t' r
  obtain ⟨s',i,p',h',u,j⟩ := r _ hn
  have eq := prefix_unique q q' p p' h h' t'
  subst s'
  have eq := map_at k u
  subst i
  exact l ⟨s,_,p,h,a,(e _ ((M.mem_succ _ _).mpr (.inr rfl))).mpr j⟩

def Baire (M : ZFCModel.{u}) (Y : M.obj) :=
  ∀ b, M.mem b Y ↔ M.Map b M.omega M.omega

def closed_graph (M : ZFCModel.{u}) (P t Y R : M.obj) :=
  ∀ z b, M.mem z P → M.mem b Y → ¬M.atPair R z b →
    ∃ U n, OpenSquare M P t U ∧ M.mem z U ∧ M.mem n M.omega ∧
      ∀ z' b', M.mem z' U → M.mem b' Y → extendsAt M n b b' → ¬M.atPair R z' b'

theorem pull_branch (p : ∀ U, M.mem U t ↔ CantorOpen M U) (y : Baire M Y)
    (w : words M F) (k : M.Map d F M.omega) (h : outOfSquare M P t f) :
    ∃ R, M.Rel P Y R (fun z b => followsTree M M.omega d (M.app f z) b) ∧
      closed_graph M P t Y R := by
  obtain ⟨R,q⟩ := M.relate P Y (push f (push d (M.env M.omega)))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ followsTree M (s 4) (s 3) x (s 1))
    (by unfold followsTree; sets16410)
  have r : M.Rel P Y R (fun z b => followsTree M M.omega d (M.app f z) b) := by
    refine ⟨q.1,?_⟩
    intro z b hz hb
    rw [q.2 _ _ hz hb]
    constructor
    · rintro ⟨x,u,j⟩
      change M.atPair f z x at u
      rw [map_at h.1 u]
      exact j
    · exact fun j => ⟨_,(h.1.2 _ hz).2,j⟩
  refine ⟨R,r,?_⟩
  intro z b hz hb l
  obtain ⟨n,i,hn,hi,loc⟩ := branch_closed w k ((y _).mp hb) (fun j => l ((r.2 _ _ hz hb).mpr j))
  obtain ⟨C,c,s⟩ := cylinder p hi (M.app f z)
  obtain ⟨U,u,g⟩ := h.2 _ c
  refine ⟨U,n,u,(g _).mpr ⟨hz,(s _).mpr ⟨(h.1.2 _ hz).1,.self _ _ _⟩⟩,hn,?_⟩
  intro z' b' hz' hb' a j
  obtain ⟨m,v⟩ := (g _).mp hz'
  exact loc _ _ ((s _).mp v).2 ((y _).mp hb') a ((r.2 _ _ m hb').mp j)

end IU13B.ModelBT.Wadge
