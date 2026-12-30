import IU13BNativeGStarSameHistoryLower

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

def CodedGStarPred (M : ZFCModel.{0}) (ω k j t old : M.obj) : Prop :=
  M.mem j ω ∧ k = M.succ j ∧ M.Map old j ω ∧
    ∀ i a, M.mem i j → M.atPair old i a → M.atPair t i a

def CodedGStarNonroot (M : ZFCModel.{0})
    (ω n l k t u lens words subtypes exceeds : M.obj) : Prop :=
  M.mem l n ∧ ∃ j s w,
    M.atPair lens l j ∧ M.atPair words l s ∧ M.atPair subtypes l w ∧
    CodedGStarPred M ω k j t s ∧ M.atPair exceeds u w

def CodedGStarII (M : ZFCModel.{0})
    (ω zero X Types Arity Domain Elastic Roots Exceeds Payload Marks
      n l k t u s rankX prevU lens words subtypes xs : M.obj) : Prop :=
  M.mem n ω ∧ M.mem k ω ∧ M.Map t k ω ∧ M.mem u Types ∧
  M.atPair Arity u (M.succ (M.succ k)) ∧ M.mem u Elastic ∧ M.Map xs n X ∧ M.Map s k X ∧
  (∀ i, M.mem i k → M.mem i n ∧ ∀ a, M.atPair s i a → M.atPair xs i a) ∧
  (∃ row key c, M.atPair Payload u row ∧ key = M.ordered s t ∧
      M.atPair Marks key c ∧ M.mem c row) ∧
  (∃ d, M.atPair Domain u d ∧ ((n = zero ∧ M.mem rankX d) ∨
    (n ≠ zero ∧ ∃ d', M.atPair Domain prevU d' ∧ M.mem d' d))) ∧
  ((k = zero ∧ M.mem u Roots) ∨
   (k ≠ zero ∧ CodedGStarNonroot M ω n l k t u lens words subtypes Exceeds))

private theorem coded_gstar_pred_iff {k j t old : M.obj} (tm : M.Map t k M.omega) :
    CodedGStarPred M M.omega k j t old ↔ GStarPred M k j t old := by
  constructor
  · rintro ⟨jw,kj,om,h⟩
    exact ⟨jw,kj,om,fun i hi => (map_at tm (h _ _ hi (om.2 _ hi).2)).symm⟩
  · rintro ⟨jw,kj,om,h⟩
    refine ⟨jw,kj,om,?_⟩
    intro i a hi ha
    have ik : M.mem i k := by
      rw [kj]
      exact (M.mem_succ _ _).mpr (.inl hi)
    rw [← map_at om ha,h _ hi]
    exact (tm.2 _ ik).2

private theorem coded_gstar_nonroot_iff {n l k t u lens words subtypes exceeds : M.obj}
    (tm : M.Map t k M.omega) :
    CodedGStarNonroot M M.omega n l k t u lens words subtypes exceeds ↔
      GStarNonroot M n l k t u lens words subtypes exceeds := by
  constructor
  · rintro ⟨nl,j,s,w,hl,hs,hw,h,ex⟩
    exact ⟨nl,j,s,w,hl,hs,hw,(coded_gstar_pred_iff tm).mp h,ex⟩
  · rintro ⟨nl,j,s,w,hl,hs,hw,h,ex⟩
    exact ⟨nl,j,s,w,hl,hs,hw,(coded_gstar_pred_iff tm).mpr h,ex⟩

theorem actual_coded_II_exact {Atoms : GStarAtoms M} (r : GStarRound M)
    {Payload Marks Types rankX prevU lens words subtypes xs : M.obj}
    (pm : M.Map Payload Atoms.types Types)
    (auth : ∀ u s t, Atoms.node u s t ↔ ActualPayloadNode M Payload Marks u s t) :
    CodedGStarII M M.omega M.empty Atoms.X Atoms.types Atoms.arity Atoms.domain
      Atoms.elastic Atoms.root Atoms.exceeds Payload Marks r.n r.l r.k r.t r.u r.s
      rankX prevU lens words subtypes xs ↔
      GStarII Atoms r rankX prevU lens words subtypes xs := by
  have parent (tm : M.Map r.t r.k M.omega) :
      (r.k = M.empty ∧ M.mem r.u Atoms.root ∨ r.k ≠ M.empty ∧
        CodedGStarNonroot M M.omega r.n r.l r.k r.t r.u lens words subtypes Atoms.exceeds) ↔
      (r.k = M.empty ∧ M.mem r.u Atoms.root ∨ r.k ≠ M.empty ∧
        GStarNonroot M r.n r.l r.k r.t r.u lens words subtypes Atoms.exceeds) :=
    or_congr Iff.rfl (and_congr Iff.rfl (coded_gstar_nonroot_iff tm))
  constructor
  · rintro ⟨nw,kw,tm,ut,ar,el,xm,sm,sread,⟨row,key,c,ur,rfl,mark,ct⟩,dom,pa⟩
    have node := (auth _ _ _).mpr ⟨c,mark,(map_at pm ur).symm ▸ ct⟩
    refine ⟨nw,kw,tm,ut,ar,el,xm,sm,?_,node,dom,(parent tm).mp pa⟩
    intro i hi
    exact ⟨(sread _ hi).1,(map_at xm ((sread _ hi).2 _ (sm.2 _ hi).2)).symm⟩
  · rintro ⟨nw,kw,tm,ut,ar,el,xm,sm,sread,node,dom,pa⟩
    obtain ⟨c,mark,ct⟩ := (auth _ _ _).mp node
    refine ⟨nw,kw,tm,ut,ar,el,xm,sm,?_,⟨_,_,c,(pm.2 _ ut).2,rfl,mark,ct⟩,dom,(parent tm).mpr pa⟩
    intro i hi
    obtain ⟨inN,ev⟩ := sread _ hi
    refine ⟨inN,fun a ea => ?_⟩
    rw [← map_at sm ea,ev]
    exact (xm.2 _ inN).2

end IU13B1.NativeGstar
