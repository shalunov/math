import IU13BEmbEvalTotal

/-! Extensional comparison of two evaluated names by an internal
relation matching their active children in both directions. Foundation
is used in M on the first coordinates of disagreements. -/
namespace IU13B1.Large.Emb.Eval
open IU16410 IU16410.ZFCModel

theorem eq_by_children {M : ZFCModel.{0}} {T D R : M.obj} (t : M.isTrans D)
    (recurs : ∀ a, M.mem a D → ∀ b, M.mem b D → (M.atPair R a b ↔
      ((∀ x, Child M T a x → ∃ y, Child M T b y ∧ M.atPair R x y) ∧
       (∀ y, Child M T b y → ∃ x, Child M T a x ∧ M.atPair R x y))))
    {a b x y : M.obj} (ha : M.mem a D) (hb : M.mem b D)
    (vx : Value M T a x) (vy : Value M T b y) :
    M.atPair R a b ↔ x = y := by
  obtain ⟨E,cut⟩ := M.cut D (push T (push D (M.env R)))
    (fun s => ∃ c u v, M.mem c (s 2) ∧ Value M (s 1) (s 0) u ∧
      Value M (s 1) c v ∧ ¬ (M.atPair (s 3) (s 0) c ↔ u = v))
    (by repeat first | apply dValue | apply IU16410.ZFCModel.D.some | apply IU16410.ZFCModel.D.both | apply IU16410.ZFCModel.D.atom |
          apply IU16410.ZFCModel.D.neg | apply IU16410.ZFCModel.D.iff | apply IU16410.ZFCModel.D.atPair | apply IU16410.ZFCModel.D.equal)
  change ∀ z, M.mem z E ↔ M.mem z D ∧ ∃ c u v, M.mem c D ∧ Value M T z u ∧
    Value M T c v ∧ ¬ (M.atPair R z c ↔ u = v) at cut
  apply Classical.byContradiction
  intro failure
  obtain ⟨z,hz,low⟩ := minimal_child t (fun _ h => ((cut _).mp h).1)
    ((cut _).mpr ⟨ha,b,x,y,hb,vx,vy,failure⟩) T
  obtain ⟨zd,c,u,v,cd,hu,hv,bad⟩ := (cut _).mp hz
  have step {r s i j : M.obj} (l : Child M T z r) (m : Child M T c s)
      (p : Value M T r i) (q : Value M T s j) : M.atPair R r s ↔ i = j :=
    Classical.byContradiction fun k =>
      low r l ((cut _).mpr ⟨l.inside t zd,s,i,j,m.inside t cd,p,q,k⟩)
  apply bad
  rw [recurs z zd c cd]
  constructor
  · intro h
    apply M.laws.ext
    intro i
    constructor
    · intro hi
      obtain ⟨r,l,p⟩ := hu.children.2 i hi
      obtain ⟨s,m,k⟩ := h.1 r l
      obtain ⟨j,q,hj⟩ := hv.children.1 s m
      rw [(step l m p q).mp k]
      exact hj
    · intro hi
      obtain ⟨s,m,q⟩ := hv.children.2 i hi
      obtain ⟨r,l,k⟩ := h.2 s m
      obtain ⟨j,p,hj⟩ := hu.children.1 r l
      rw [← (step l m p q).mp k]
      exact hj
  · intro h
    constructor
    · intro r l
      obtain ⟨i,p,hi⟩ := hu.children.1 r l
      obtain ⟨s,m,q⟩ := hv.children.2 i (h ▸ hi)
      exact ⟨s,m,(step l m p q).mpr rfl⟩
    · intro s m
      obtain ⟨i,q,hi⟩ := hv.children.1 s m
      obtain ⟨r,l,p⟩ := hu.children.2 i (h.symm ▸ hi)
      exact ⟨r,l,(step l m p q).mpr rfl⟩

end IU13B1.Large.Emb.Eval
