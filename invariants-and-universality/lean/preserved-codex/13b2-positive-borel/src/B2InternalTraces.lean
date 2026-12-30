import B2InternalTests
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

open IU13B.ModelBT IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals
open IU13B.ModelBT.Line.Dyad IU13B.ModelBT.Wadge.Rank

theorem eventual_exact : Eventual V V.omega x ↔ Line.Dyad.Eventually V V.omega x := by
  refine ⟨tailFits,?_⟩
  rintro ⟨n,i,w⟩
  refine ⟨V.succ n,V.laws.infinity.1.2 _ i,?_⟩
  intro j h d
  have v : V.mem n j := by
    rcases V.omega_ord.2.2 _ _ i h with e|e|e
    · exact (d ((V.mem_succ _ _).mpr (.inr e.symm))).elim
    · exact e
    exact (d ((V.mem_succ _ _).mpr (.inl e))).elim
  have l := V.laws.infinity.1.2 _ i
  have b : V.mem n (V.succ n) := (V.mem_succ _ _).mpr (.inr rfl)
  exact w.elim (fun y => iff_of_true (y _ h v) (y _ l b))
    fun y => iff_of_false (y _ h v) (y _ l b)

theorem internalTraces (ct : ∀ U, V.mem U T ↔ CantorOpen V U)
    (c : Generated V (C V) T B) (h : Traces V T B A) : closedTests V A := by
  intro U f u p z
  obtain ⟨K,l⟩ := V.cut (C V) (V.env U) (fun s => ¬V.mem (s 0) (s 1)) (by int16410)
  have k : Closed V (C V) T K := by
    refine ⟨fun _ m => ((l _).mp m).1,U,(ct _).mpr u,fun x => ⟨?_,?_⟩⟩
    · exact fun a => ⟨u.1 _ a,fun b => ((l _).mp b).2 a⟩
    exact fun a => Classical.byContradiction fun b => a.2 ((l _).mpr ⟨a.1,b⟩)
  obtain ⟨D,d,s⟩ := h K f k (internalContinuous ct p) fun x m e =>
    z x (k.1 _ m) ((l _).mp m).2 (eventual_exact.mpr e)
  exact ⟨D,fromGenerated ct c d,fun _ m =>
    (s _).trans (and_congr_left' ((l _).trans (and_iff_right m)))⟩

theorem internalSections (ct : ∀ U, V.mem U T ↔ CantorOpen V U)
    (c : Generated V (C V) T B) (e : Sections V (C V) B A) : vertical V A := by
  intro x m
  obtain ⟨F,n,l⟩ := e _ m
  exact ⟨F,fromGenerated ct c n,fun _ r => (l _).trans (and_iff_right r)⟩

end IU13B2.Dyadic.InternalTree.Loom
