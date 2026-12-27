import DyaStages
/-! With a common stem, only the hands grow. Every comparison is
reflexive on the tape, so there are no additional output tests. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {A : Stock V} {s H K f L D : V.obj} {G : Set V.obj}

theorem same_stem (m : V.Map f (C V) (C V)) (a : PairOK A s H) (b : PairOK A s K) :
    let u := V.ordered s (V.sUnion (V.pair H K))
    Refines (second A f m) u (V.ordered s H) ∧
    Refines (second A f m) u (V.ordered s K) := by
  intro u
  have ok : V.mem u A.Q := (stock_pair A _ _).mpr
    ⟨a.1,merge_family A.handsets a.2.1 b.2.1,a.2.2⟩
  have both (J : V.obj) (c : PairOK A s J) (sub : V.sub J (V.sUnion (V.pair H K))) :
      Refines (second A f m) u (V.ordered s J) :=
    ⟨ok,(stock_pair A _ _).mpr c,(edge_pair _ _ _ _ _ _ _ _).mpr
      ⟨fun _ t => t,sub,(refl_compare A m c).2.2⟩⟩
  exact ⟨both H a (fun _ t => (union_iff _ _ _ _).mpr (.inl t)),
    both K b (fun _ t => (union_iff _ _ _ _).mpr (.inr t))⟩

theorem successor_same_stem (A : Stock V) (g : Generic (first V) G)
    {s H K : (Ext g).obj} (a : PairOK (refresh A g) s H) (b : PairOK (refresh A g) s K) :
    let u := (Ext g).ordered s ((Ext g).sUnion ((Ext g).pair H K))
    Refines (successor A g) u ((Ext g).ordered s H) ∧
    Refines (successor A g) u ((Ext g).ordered s K) :=
  same_stem (real_assignment g) a b

def InternalAnti (A : Stock V) (L D : V.obj) :=
  V.sub D A.Q ∧ anti V A.Q L D

theorem equal_on_stem (m : V.Map f (C V) (C V))
    (edges : ∀ a b, V.atPair L a b ↔ Refines (second A f m) a b)
    (h : InternalAnti A L D) (a : V.mem (V.ordered s H) D) (b : V.mem (V.ordered s K) D) :
    V.ordered s H = V.ordered s K := by
  obtain ⟨u,v⟩ := same_stem m ((stock_pair A _ _).mp (h.1 _ a)) ((stock_pair A _ _).mp (h.1 _ b))
  exact h.2 _ _ a b ⟨_,u.1,(edges _ _).mpr u,(edges _ _).mpr v⟩

def ValidStems (A : Stock V) (T : V.obj) :=
  ∀ s, V.mem s T ↔ V.mem s A.stems ∧ Stem V V.omega (C V) s

theorem valid_stems_exist (A : Stock V) : ∃ T, ValidStems A T := by
  obtain ⟨T,t⟩ := V.cut A.stems (push V.omega (V.env (C V)))
    (fun z => Stem V (z 1) (z 2) (z 0)) (by apply dStem)
  exact ⟨T,t⟩

def Projection (V : ZFCModel.{0}) (D T j : V.obj) :=
  V.Map j D T ∧ V.InjOn j D ∧ ∀ s H, V.mem (V.ordered s H) D → V.app j (V.ordered s H) = s

theorem stem_projection (m : V.Map f (C V) (C V))
    (edges : ∀ a b, V.atPair L a b ↔ Refines (second A f m) a b)
    (h : InternalAnti A L D) {T : V.obj} (t : ValidStems A T) :
    ∃ j, Projection V D T j := by
  obtain ⟨R,r⟩ := V.relate D T (V.env D) (fun z => ∃ H, z 0 = V.ordered (z 1) H) (by int16410)
  change V.Rel D T R (fun a s => ∃ H, a = V.ordered s H) at r
  obtain ⟨j,k,p⟩ := select r (fun a ha => by
    obtain ⟨s,H,c,rfl⟩ := split_stock A (h.1 _ ha)
    exact ⟨s,(t _).mpr ⟨c.1,c.2.2⟩,H,rfl⟩)
  refine ⟨j,k,?_,fun s H a => ?_⟩
  · intro a b ha hb e
    obtain ⟨I,i⟩ := p a ha
    obtain ⟨J,l⟩ := p b hb
    rw [e] at i
    exact i.trans ((equal_on_stem m edges h (i ▸ ha) (l ▸ hb)).trans l.symm)
  · obtain ⟨J,l⟩ := p _ a
    exact (ordered_inj (M := V) l).1.symm

end IU13B2.Dyadic.StemCode
