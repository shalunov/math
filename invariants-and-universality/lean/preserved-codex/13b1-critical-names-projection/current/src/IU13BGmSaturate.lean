import IU13BGmFixed
import IU13BEmbSatDefs
import IU11121Foundation

/-! Restriction of the atomic forcing relation to a transitive set of
names. The same relation works for every generic and for all complete
equality tables on this domain. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU11121.Extension IU11121.Forcing

theorem saturation {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
    (C : Presentation P) {X : M.obj} {G : Set M.obj} (g : Generic P G)
    (tx : M.isTrans X) (A : M.obj) :
    ∃ B, (∀ t, M.mem t B → ∃ x i, M.mem x X ∧ M.mem i C.carrier ∧ t = M.ordered x i) ∧
      (∀ x, M.mem x X → (g.mem (g.name x) (g.name A) ↔ ∃ p ∈ G, M.atPair B x p)) ∧
      ∀ S, CompleteRows C X S →
        (∀ z, M.mem z S → ∃ p x y, M.mem p C.carrier ∧ M.mem x X ∧ M.mem y X ∧
          z = M.ordered p (M.ordered x y)) → Saturated M C.edges S B := by
  obtain ⟨B,r⟩ := M.relate X C.carrier (push C.edges (M.env A))
    (fun s => Belongs M (s 2) (s 1) (s 0) (s 3)) (by apply dBelongs)
  change M.Rel X C.carrier B (fun x p => Belongs M C.edges p x A) at r
  refine ⟨B,r.1,?_,?_⟩
  · intro x hx
    have h : g.mem (g.name x) (g.name A) ↔ ∃ p ∈ G, Belongs M C.edges p x A :=
      satisfaction C g (.mem 0 1) (push x (M.env A))
    exact h.trans (exists_congr fun p => and_congr_right fun hp =>
      (r.2 _ _ hx ((C.valid p).mpr (g.valid p hp))).symm)
  · intro S complete bounded p q x y edge member row
    have le := (C.edge _ _).mp edge
    obtain ⟨_,_,_,_,u,v,e⟩ := bounded _ row
    obtain ⟨rfl,f⟩ := ordered_inj (M := M) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) f
    have m := (r.2 x p u ((C.valid p).mpr le.2.1)).mp member
    have eq := (match_iff C le.1).mp ((complete.bisim tx le.1 u v).mp row)
    obtain ⟨z,hz,a⟩ := ((belongs_iff C le.2.1).mp m).mono le
    exact (r.2 y q v ((C.valid q).mpr le.1)).mpr
      ((belongs_iff C le.1).mpr ⟨z,hz,.chain (.flip eq) a⟩)

end IU13B1.Large
