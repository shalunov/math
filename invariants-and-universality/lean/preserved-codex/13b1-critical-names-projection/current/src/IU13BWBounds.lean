import IU13BWBoundsCut

/-! Rank control for bounded certificates in internal limit levels.
Every member of the relation has its three coordinates in a single
earlier level. Two Kuratowski ordered pairs use four further levels. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (C : Presentation P) {X T θ H β p x y : M.obj}

theorem common_bound {A B : M.obj} (o : M.Ordinal θ) (h : levels M θ H)
    (a : M.mem A (M.app H θ)) (b : M.mem B (M.app H θ)) :
    ∃ γ, M.mem γ θ ∧ M.sub A (M.app H γ) ∧ M.sub B (M.app H γ) := by
  obtain ⟨i,m,u⟩ := (h.2 _ (at_top _ _) _).mp a
  obtain ⟨j,n,w⟩ := (h.2 _ (at_top _ _) _).mp b
  rcases o.2.2 _ _ m n with rfl|e|e
  · exact ⟨i,m,u,w⟩
  · exact ⟨j,n,fun _ z => h.mono o (below_top n) e _ (u _ z),w⟩
  · exact ⟨i,m,u,fun _ z => h.mono o (below_top m) e _ (w _ z)⟩

theorem triples_mem {D : M.obj} (o : M.Ordinal θ)
    (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ) (h : levels M θ H)
    (d : M.mem D (M.app H θ)) (x' : M.mem X (M.app H θ))
    (bd : ∀ z, M.mem z T → ∃ r a b, M.mem r D ∧ M.mem a X ∧ M.mem b X ∧
      z = M.ordered r (M.ordered a b)) : M.mem T (M.app H θ) := by
  obtain ⟨γ,m,u,w⟩ := common_bound o h d x'
  have m₁ := lim _ m
  have m₂ := lim _ m₁
  have m₃ := lim _ m₂
  have m₄ := lim _ m₃
  refine (h.2 _ (at_top _ _) T).mpr ⟨_,m₄,?_⟩
  intro z hz
  obtain ⟨r,a,b,p,q,s,rfl⟩ := bd _ hz
  have ab := ordered_at h (below_top m₁) (below_top m₂) (at_top _ _) (at_top _ _)
    (w _ q) (w _ s)
  have r₁ := h.mono o (below_top m₁) (at_top _ _) _ (u _ p)
  have r₂ := h.mono o (below_top m₂) (at_top _ _) _ r₁
  exact ordered_at h (below_top m₃) (below_top m₄) (at_top _ _) (at_top _ _) r₂ ab

theorem certificate_mem (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (d : M.mem C.carrier (M.app H θ)) (m : M.mem β θ)
    (bd : ∀ z, M.mem z T → ∃ r a b, M.mem r C.carrier ∧ M.mem a (M.app H β) ∧
      M.mem b (M.app H β) ∧ z = M.ordered r (M.ordered a b)) :
    M.mem T (M.app H θ) :=
  triples_mem o lim h d (level_mem h (at_top _ _) m) bd

theorem certificate_below (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (d : M.mem C.carrier (M.app H θ)) (m : M.mem β θ)
    (v : P.valid p) (mx : M.mem x (M.app H β)) (my : M.mem y (M.app H β))
    (u : Bisim M C.edges p x y) :
    ∃ T, M.mem T (M.app H θ) ∧ Certificate P T ∧ M.atPair T p (M.ordered x y) ∧
      ∀ z, M.mem z T → ∃ r a b, M.mem r C.carrier ∧ M.mem a (M.app H β) ∧
        M.mem b (M.app H β) ∧ z = M.ordered r (M.ordered a b) := by
  obtain ⟨W,k,w,s⟩ := bounded_certificate C (h.trans o (below_top m)) v mx my u
  exact ⟨W,certificate_mem C o lim h d m s,k,w,s⟩

theorem bisim_iff_certificate_mem (o : M.Ordinal θ)
    (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (d : M.mem C.carrier (M.app H θ)) (v : P.valid p)
    (mx : M.mem x (M.app H θ)) (my : M.mem y (M.app H θ)) :
    Bisim M C.edges p x y ↔
      ∃ T, M.mem T (M.app H θ) ∧ Certificate P T ∧ M.atPair T p (M.ordered x y) := by
  constructor
  · intro u
    obtain ⟨i,m,a,b⟩ := common_bound o h mx my
    have n := lim i m
    obtain ⟨W,j,k,w,_⟩ := certificate_below C o lim h d n v
      ((h.2 _ (below_top n) _).mpr ⟨_,at_top _ _,a⟩)
      ((h.2 _ (below_top n) _).mpr ⟨_,at_top _ _,b⟩) u
    exact ⟨W,j,k,w⟩
  · rintro ⟨W,_,k,w⟩
    exact (witness_iff C).mpr ⟨W,w,k⟩

end IU13B1.SmallNames
