import B2FreshDense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
variable {gs : Set V.obj} {z : Generic (levyOrder V δ) gs}

def moveReadback (V : ZFCModel.{0}) {δ : V.obj} {gs : Set V.obj}
    (z : Generic (levyOrder V δ) gs) (ρ : V.obj)
    (F : (extension (levyPresentation V δ) z).obj) :=
  let M := levyPresentation V δ
  let E := extension M z
  let e := checkInclusion M z
  ∀ p ∈ gs, ∀ i a, V.atPair p i a → E.app F (e.j i) = e.j (V.app ρ a)

theorem moveReadback.make (z : Generic (levyOrder V δ) gs)
    (non : ∃ a, V.mem a δ) (h : V.Map ρ δ D) (s : V.Onto ρ δ D) :
    let M := levyPresentation V δ
    let E := extension M z
    let e := checkInclusion M z
    ∃ F, moveAlphabet E (e.j D) F ∧ moveReadback V z ρ F := by
  intro M E e
  let Q := E.sUnion (filterObj M z)
  obtain ⟨q,u⟩ := levy_generic_union_surjects z non
  change E.Map Q E.omega (e.j δ) at q
  change ∀ x, E.mem x (e.j δ) → ∃ i, E.mem i E.omega ∧ E.atPair Q i x at u
  obtain ⟨R,r⟩ := E.relate E.omega (e.j D) (push Q (E.env (e.j ρ)))
    (fun s => ∃ x, E.atPair (s 2) (s 0) x ∧ E.atPair (s 3) x (s 1)) (by sets16410)
  change E.Rel E.omega (e.j D) R (fun i y => ∃ x, E.atPair Q i x ∧ E.atPair (e.j ρ) x y) at r
  obtain ⟨F,m,k⟩ := select r (by
    intro i l
    obtain ⟨x,w,t⟩ := (e.members _ _).mp (q.2 _ l).1
    exact ⟨_,(e.mem _ _).mpr (h.2 x w).1,_,t.symm ▸ (q.2 _ l).2,
      (e.graph _ _ _).mpr (h.2 _ w).2⟩)
  have read : ∀ i x, E.atPair Q i (e.j x) → E.app F i = e.j (V.app ρ x) := by
    intro i x a
    have l := (pair_domain q a).1
    obtain ⟨b,v,d⟩ := k _ l
    have c := (map_at q v).symm.trans (map_at q a)
    rw [c] at d
    obtain ⟨y,_,w⟩ := (e.members _ _).mp (m.2 _ l).1
    rw [← w] at d
    exact w.symm.trans (congrArg e.j (map_at h ((e.graph _ _ _).mp d)).symm)
  have onto : ∀ y, E.mem y (e.j D) → ∃ i, E.mem i E.omega ∧ E.atPair F i y := by
    intro y l
    obtain ⟨v,t,rfl⟩ := (e.members _ _).mp l
    obtain ⟨x,w,rfl⟩ := s _ t
    obtain ⟨i,j,b⟩ := u _ ((e.mem _ _).mpr w)
    exact ⟨i,j,read i x b ▸ (m.2 _ j).2⟩
  refine ⟨F,⟨m,fun _ _ t => legal_move_table m onto t⟩,?_⟩
  intro p l i a b
  apply read
  change E.mem (E.ordered (e.j i) (e.j a)) Q
  rw [← e.ordered]
  exact (E.laws.union_spec _ _).mpr ⟨e.j p,((extension_spec M z).2.2.1 _).mpr
    ⟨p,l,rfl⟩,(e.mem _ _).mpr b⟩


end IU13B2.Dyadic.InternalTree.Loom
