import IU13BWStrong
import IU13BEmbFixed
import IU13BDomExtension

/-! Use an actual ground injection into an ordinal. Label the order and
each name row by that injection, and read them with the same generic. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

def LabelOrder (_A : Presentation P) (b f D R : M.obj) :=
  (∀ i, M.mem i D ↔ ∃ p, P.valid p ∧ M.app f p = i) ∧ M.sub D b ∧
  (∀ t, M.mem t R → ∃ i k, M.mem i b ∧ M.mem k b ∧ t = M.ordered i k) ∧
  (∀ i k, M.atPair R i k ↔ ∃ p q, Refines P p q ∧ M.app f p = i ∧ M.app f q = k)

theorem label_order (m : M.Map f A.carrier b) :
    ∃ D R, LabelOrder A b f D R := by
  obtain ⟨D,d⟩ := M.cut b (M.env f)
    (fun s => ∃ p, M.atPair (s 1) p (s 0)) (by int16410)
  change ∀ i, M.mem i D ↔ M.mem i b ∧ ∃ p, M.atPair f p i at d
  obtain ⟨R,r⟩ := M.relate b b (push f (M.env A.edges))
    (fun s => ∃ p q, M.atPair (s 3) p q ∧ M.atPair (s 2) p (s 0) ∧ M.atPair (s 2) q (s 1))
    (by int16410)
  change M.Rel b b R (fun i k => ∃ p q, M.atPair A.edges p q ∧ M.atPair f p i ∧
    M.atPair f q k) at r
  refine ⟨D,R,?_,fun _ h => ((d _).mp h).1,r.1,?_⟩
  · intro i
    rw [d]
    constructor
    · rintro ⟨_,p,e⟩
      exact ⟨_,(A.valid _).mp (pair_domain m e).1,map_at m e⟩
    · rintro ⟨p,v,rfl⟩
      obtain ⟨u,w⟩ := m.2 _ ((A.valid _).mpr v)
      exact ⟨u,p,w⟩
  · intro i k
    constructor
    · intro e
      obtain ⟨x,y,hx,hy,h⟩ := r.1 _ e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
      obtain ⟨p,q,t,u,v⟩ := (r.2 _ _ hx hy).mp e
      exact ⟨p,q,(A.edge _ _).mp t,map_at m u,map_at m v⟩
    · rintro ⟨p,q,t,rfl,rfl⟩
      obtain ⟨u,w⟩ := m.2 _ ((A.valid _).mpr t.1)
      obtain ⟨v,z⟩ := m.2 _ ((A.valid _).mpr t.2.1)
      exact (r.2 _ _ u v).mpr ⟨p,q,(A.edge _ _).mpr t,w,z⟩

theorem LabelOrder.refines (d : LabelOrder A b f D R) (inj : M.InjOn f A.carrier)
    {p q : M.obj} (u : P.valid p) (w : P.valid q) :
    M.atPair R (M.app f p) (M.app f q) ↔ Refines P p q := by
  rw [d.2.2.2]
  constructor
  · rintro ⟨x,y,t,a,c⟩
    obtain rfl := inj _ _ ((A.valid _).mpr t.1) ((A.valid _).mpr u) a
    obtain rfl := inj _ _ ((A.valid _).mpr t.2.1) ((A.valid _).mpr w) c
    exact t
  · exact fun h => ⟨_,_,h,rfl,rfl⟩

noncomputable def base : Inclusion M (extension A g) :=
  ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩

def LabelFilter (A : Presentation P) {G : Set M.obj} (g : Generic P G) (f : M.obj)
    (T : (extension A g).obj) :=
  ∀ i, (extension A g).mem i T ↔ ∃ p ∈ G, check A g (M.app f p) = i

theorem label_filter (m : M.Map f A.carrier b) : ∃ T, LabelFilter A g f T := by
  let E := extension A g
  let e := base A g
  obtain ⟨T,t⟩ := E.cut (e.j b) (push (filterObj A g) (E.env (e.j f)))
    (fun s => ∃ p, E.mem p (s 1) ∧ E.atPair (s 2) p (s 0)) (by int16410)
  change ∀ i, E.mem i T ↔ E.mem i (e.j b) ∧ ∃ p, E.mem p (filterObj A g) ∧ E.atPair (e.j f) p i at t
  refine ⟨T,fun i => (t _).trans ?_⟩
  constructor
  · rintro ⟨ib,z,u,v⟩
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp ib
    obtain ⟨p,hp,rfl⟩ := (filter_mem A g _).mp u
    exact ⟨p,hp,congrArg e.j (map_at m ((e.graph _ _ _).mp v))⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨u,v⟩ := m.2 _ ((A.valid _).mpr (g.valid _ hp))
    exact ⟨(e.mem _ _).mpr u,_,(filter_mem A g _).mpr ⟨p,hp,rfl⟩,(e.graph _ _ _).mpr v⟩

end IU13B1.SmallNames
