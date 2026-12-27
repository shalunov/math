import IU13BLFinite

/-! Definable semantics of a table of forcing values. This is a predicate
of two actual sets in the final model. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {E : ZFCModel.{0}} {e : Inclusion M E} {T Y Z L t y z : E.obj}
  {k r u x : M.obj}
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
  {G : Set M.obj} (g : Generic P G) {F K : E.obj}

def Hit (E : ZFCModel.{0}) (T A s : E.obj) :=
  ∃ p, E.mem p T ∧ E.atPair A p s

def Meaning (E : ZFCModel.{0}) (T n U F A K : E.obj) :=
  E.sub K F ∧ ∀ s t, E.mem s U → E.mem t F → Realizes E T n s t →
    (E.mem t K ↔ Hit E T A s)

theorem dMeaning (E : ZFCModel.{0}) (T n U F A K : ℕ) :
    E.D (fun a => Meaning E (a T) (a n) (a U) (a F) (a A) (a K)) := by
  unfold Meaning Sets.sub Hit
  repeat first | apply dRealizes | apply ZFCModel.D.atom | apply ZFCModel.D.atPair |
    apply ZFCModel.D.both | apply ZFCModel.D.imp | apply ZFCModel.D.every |
    apply ZFCModel.D.some | apply ZFCModel.D.iff

def Interprets (e : Inclusion M E) (G : Set M.obj) (T : E.obj) (n U : M.obj)
    (F : E.obj) (A : M.obj) (K : E.obj) :=
  E.sub K F ∧ ∀ s t, M.mem s U → E.mem t F → ReadsAs e T n s t →
    (E.mem t K ↔ ∃ p ∈ G, M.atPair A p s)

def Trace (e : Inclusion M E) (G : Set M.obj) (T : E.obj) :=
  ∀ z, E.mem z T ↔ ∃ p ∈ G, e.j p = z

theorem hit_iff (h : Trace e G T) :
    Hit E T (e.j A) (e.j s) ↔ ∃ p ∈ G, M.atPair A p s := by
  constructor
  · rintro ⟨z,hz,r⟩
    obtain ⟨p,hp,rfl⟩ := (h _).mp hz
    exact ⟨_,hp,(e.graph _ _ _).mp r⟩
  · rintro ⟨p,hp,r⟩
    exact ⟨_,(h _).mpr ⟨_,hp,rfl⟩,(e.graph _ _ _).mpr r⟩

theorem meaning_iff (h : Trace e G T) (u : Tuples M n W U) (v : codes E (e.j n) Y F) :
    Meaning E T (e.j n) (e.j U) F (e.j A) K ↔ Interprets e G T n U F A K := by
  apply and_congr_right
  intro _
  constructor
  · intro d s t hs ht r
    exact (d _ _ ((e.mem _ _).mpr hs) ht
      ((real_iff (u.1 _ hs) ((v _).mp ht) (fun _ a => a)).mpr r)).trans (hit_iff h)
  · intro d s t hs ht r
    obtain ⟨x,mx,rfl⟩ := (e.members _ _).mp hs
    exact (d _ _ mx ht ((real_iff (u.1 _ mx) ((v _).mp ht) (fun _ a => a)).mp r)).trans
      (hit_iff h).symm

end IU13B1.Large.Lift
