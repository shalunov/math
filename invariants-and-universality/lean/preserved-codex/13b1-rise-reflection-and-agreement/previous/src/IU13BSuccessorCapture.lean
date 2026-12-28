import IU13BSuccessorPull

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

open IU11121.Extension IU13B1.SmallNames
variable {O : IU11121.Forcing.Order M.toSets}

/-- Read the actual filter object further up an inclusion. -/
noncomputable def later (L : Presentation O) (g : Generic O G) (i : Inclusion (extension L g) E) :
    Inclusion M E where
  j := fun x => i.j (check L g x)
  inj := fun _ _ h => (base L g).inj _ _ (i.inj _ _ h)
  members := by
    intro a t
    refine (i.members (check L g a) t).trans ?_
    constructor
    · rintro ⟨u,v,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (old_members L g _ _).mp v
      exact ⟨x,hx,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,(old_members L g _ _).mpr ⟨x,hx,rfl⟩,rfl⟩

theorem later_present (L : Presentation O) (g : Generic O G)
    (i : Inclusion (extension L g) E) :
    Present (later L g i) G (i.j (filterObj L g)) := by
  intro t
  refine (i.members (filterObj L g) t).trans ?_
  constructor
  · rintro ⟨u,v,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (filter_mem L g u).mp v
    exact ⟨p,hp,rfl⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨_,(filter_mem L g _).mpr ⟨p,hp,rfl⟩,rfl⟩

/-- A given final graph belongs to an earlier stage followed by
the two literal generics of the public dyadic iterand. The embedding
is from their actual second extension and preserves omega-one from
the earlier stage. No agreement or continuous map occurs here. -/
def Captured (E : ZFCModel.{0}) (P : E.obj) :=
  ∃ (M : ZFCModel.{0}) (A : Stock M) (N : M.obj) (a : EdgeName A N)
    (G : Set M.obj) (g : Generic (IU13B2.Dyadic.first M) G)
    (Y : Set (Ext g).obj) (k : Generic (successor A g) Y)
    (i : Inclusion (extension (secondPresentation A a g) k) E),
    let e := through g (later (secondPresentation A a g) k i)
    e.j M.omegaOne = E.omegaOne ∧ ∃ Q, e.j Q = P

theorem cover (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (stage : ∀ P, Prescriptions M P → Captured M P) : SequenceCover M T := by
  intro p a
  obtain ⟨V,A,N,b,G,g,Y,k,i,card,q,rfl⟩ := stage _ a
  let L := secondPresentation A b g
  let h := later L k i
  let e := through g h
  obtain ⟨r,c⟩ := combine (D := refresh A g) (m := real_assignment g) k (later_present L k i)
  have s := stream (D := refresh A g) (m := real_assignment g) k c
  have f := follows g h k c
  obtain ⟨U,B,d⟩ := ledger M r
  obtain ⟨Z,u,v,w⟩ := many (pull_prescriptions (e := e) card a) g f s d card
  exact ⟨U,B,Z,d.1,pieces g f s d top,u,v,w⟩

theorem missing (top : ∀ U, M.mem U T ↔ CantorOpen M U)
    (n : ¬SequenceCover M T) : ∃ P, Prescriptions M P ∧ ¬Captured M P :=
  Classical.byContradiction fun no => n (cover top fun _ a =>
    Classical.byContradiction fun t => no ⟨_,a,t⟩)

end IU13B.ModelBT.Wadge.Rank.Successor
