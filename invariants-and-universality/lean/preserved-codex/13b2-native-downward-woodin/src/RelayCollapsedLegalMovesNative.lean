import RelayLeastLegalMoveNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension

namespace IU13B2.Dyadic.InternalTree.Loom

theorem levy_move_enumeration {V : ZFCModel.{0}} {δ A ρ : V.obj} {G : Set V.obj}
    (g : Generic (levyOrder V δ) G) (nonempty : ∃ a, V.mem a δ)
    (h : V.Map ρ δ A) (onto : ∀ a, V.mem a A → ∃ i, V.mem i δ ∧ V.atPair ρ i a) :
    let M := levyPresentation V δ
    let E := extension M g
    ∃ F, E.Map F E.omega (check M g A) ∧
      ∀ a, E.mem a (check M g A) → ∃ i, E.mem i E.omega ∧ E.atPair F i a := by
  intro M E
  let e := Cross.checkInclusion M g
  let Q := E.sUnion (filterObj M g)
  obtain ⟨q,t⟩ := levy_generic_union_surjects g nonempty
  change E.Map Q E.omega (e.j δ) at q
  change ∀ a, E.mem a (e.j δ) → ∃ i, E.mem i E.omega ∧ E.atPair Q i a at t
  have er : E.Rel (e.j δ) (e.j A) (e.j ρ) (E.atPair (e.j ρ)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro z zv
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp zv
    obtain ⟨i,hi,rfl⟩ := h.1 _ ha
    exact ⟨e.j i,e.j (V.app ρ i),(e.mem _ _).mpr hi,(e.mem _ _).mpr (h.2 _ hi).1,e.ordered _ _⟩
  have rho : E.Map (e.j ρ) (e.j δ) (e.j A) := (er.map (fun i hi => by
    obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp hi
    refine ⟨e.j (V.app ρ j),(e.mem _ _).mpr (h.2 _ hj).1,
      (e.graph _ _ _).mpr (h.2 _ hj).2,?_⟩
    intro a ar ae
    obtain ⟨b,bm,rfl⟩ := (e.members _ _).mp ar
    exact congrArg e.j (map_at h ((e.graph _ _ _).mp ae)).symm)).1
  obtain ⟨F,r⟩ := E.relate E.omega (e.j A) (push Q (E.env (e.j ρ)))
    (fun s => ∃ j, E.atPair (s 2) (s 0) j ∧ E.atPair (s 3) j (s 1)) (by sets16410)
  change E.Rel E.omega (e.j A) F (fun n a => ∃ j, E.atPair Q n j ∧ E.atPair (e.j ρ) j a) at r
  have m := (r.map (fun i hi => by
    have z := (q.2 _ hi).1
    refine ⟨_,(rho.2 _ z).1,⟨_,(q.2 _ hi).2,(rho.2 _ z).2⟩,?_⟩
    rintro a _ ⟨k,hk,hr⟩
    exact (map_at rho hr).symm.trans (congrArg (E.app (e.j ρ)) (map_at q hk).symm))).1
  refine ⟨F,m,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp ha
  obtain ⟨j,hj,k⟩ := onto _ hb
  obtain ⟨i,hi,qi⟩ := t _ ((e.mem _ _).mpr hj)
  exact ⟨i,hi,(r.2 _ _ hi ha).mpr ⟨_,qi,(e.graph _ _ _).mpr k⟩⟩

/-- The first legal auxiliary move in the actual collapse extension, for each
designated position for which independent proof supplies a legal move. -/
theorem levy_least_legal_auxiliary_moves {V : ZFCModel.{0}} {δ A ρ : V.obj} {G : Set V.obj}
    (g : Generic (levyOrder V δ) G) (nonempty : ∃ a, V.mem a δ)
    (h : V.Map ρ δ A) (onto : ∀ a, V.mem a A → ∃ i, V.mem i δ ∧ V.atPair ρ i a) :
    let M := levyPresentation V δ
    let E := extension M g
    ∃ F, E.Map F E.omega (check M g A) ∧
      ∀ X R, (∀ x, E.mem x X → ∃ a, E.mem a (check M g A) ∧ E.atPair R x a) →
      ∃ I L, E.Map I X E.omega ∧ E.Map L X (check M g A) ∧
        ∀ x, E.mem x X → LeastLegal E R F x (E.app I x) ∧
          E.app L x = E.app F (E.app I x) ∧ E.atPair R x (E.app L x) := by
  intro M E
  obtain ⟨F,hF,t⟩ := levy_move_enumeration g nonempty h onto
  exact ⟨F,hF,fun _ _ d => legal_move_table hF t d⟩

end IU13B2.Dyadic.InternalTree.Loom
