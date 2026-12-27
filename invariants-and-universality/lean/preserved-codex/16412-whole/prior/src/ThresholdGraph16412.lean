import SpectrumName16412
import InternalOmittedGraph16410

/-! Failure of the full two-branch spectrum has a named witness on the two
old axes, with a genuine covering family of at most K unrestricted groups. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

open CentralPool
variable {M : ZFCModel.{0}} {D f b : M.obj}

def PrimeThreshold (N : ZFCModel.{0}) (b f : N.obj) : Prop :=
  ∀ p, Prime N p → N.app f (N.ordered N.omegaTwo p) = b

theorem threshold_iff (E : CohenExtension.{0}) {D b f : E.extension.obj}
    (hb : E.extension.Next E.extension.K b) (h : SpectrumMap E.extension b D f) :
    PrimeThreshold E.extension b f ↔ ExactSpectrum E.extension := by
  let N := E.extension
  have hi := omegaTwo_infinite N
  have hk := N.laws.K_spec.1.1.1.1 _ (two_lt_K N)
  constructor
  · intro threshold
    apply of_omission E
    obtain ⟨H,eq,u⟩ := one_universal (M := N) (extension_continuum E)
    intro p hp A ha
    have m := h.least N.omegaTwo p ⟨hi,hk,.inr hp⟩
    rw [mode_prime hp,threshold p hp] at m
    obtain ⟨S,shape,miss⟩ := witness_at_threshold (M := N) (H := H) hb m eq u A ha
    exact ⟨S,shape,discreteSIN S,miss⟩
  · rintro ⟨q,hq,formula⟩
    obtain rfl := next_unique (M := N) hb hq
    exact ((h.values hi hk).mpr (((formula _ hi hk).2.2 (fun _ m => m)).2)).2

/-- The obstruction is itself an ordinary name on the old square. -/
def NamedObstruction (E : CohenExtension.{0}) (p : E.extension.obj) : Prop :=
  let N := E.extension
  ∃ A : HostList N, ∃ P R T Y,
    N.AtMost A.index N.K ∧ Covers (literalGuests N p) N.omegaTwo N.K A ∧
    Pool A P R ∧ N.AtMost P N.K ∧ N.Rel N.omegaTwo N.omegaTwo T (N.atPair T) ∧
    OmittedBipartite P R N.omegaTwo N.omegaTwo T ∧
    E.ground.Product E.ground.omegaTwo E.ground.omegaTwo Y ∧ NamedSubset E Y T ∧
    ¬ ∃ S : GroupCode N, ∃ z l r, N.AtMost S.carrier N.omegaTwo ∧ literalGuests N p S ∧
      N.mem z S.carrier ∧ z ≠ S.id ∧ GuestIncidence S N.omegaTwo N.omegaTwo T z l r

theorem obstruction_of_cover (E : CohenExtension.{0}) {p : E.extension.obj}
    (A : HostList E.extension) (size : E.extension.AtMost A.index E.extension.K)
    (cov : Covers (literalGuests E.extension p) E.extension.omegaTwo E.extension.K A) :
    NamedObstruction E p := by
  let N := E.extension
  have small : SmallList A N.K :=
    ⟨size,fun _ hi => small_of_equinum (M := N) (cov.1 _ hi)⟩
  obtain ⟨P,R,T,pool,sp,ht,avoid⟩ :=
    fixed_continuum_pool_omission A (extension_continuum E) small
  obtain ⟨Y,hY⟩ := E.ground.cartesian E.ground.omegaTwo E.ground.omegaTwo
  have edge := ground_product E hY
  rw [(E.preserve E.ccc).omegaTwo] at edge
  have subset : N.sub T (E.includeGround Y) := fun _ m => (edge _).mpr (ht.1 _ m)
  refine ⟨A,P,R,T,Y,size,cov,pool,sp,ht,avoid,hY,name_subset E subset,?_⟩
  rintro ⟨S,z,l,r,le,shape,hz,ne,g⟩
  obtain ⟨i,hi,v,hom,inj⟩ := cov.2 S le shape
  exact ne (inj z S.id hz S.unit_mem
    ((common_central_kill pool S g avoid i hi v hom).trans hom.2.1.symm))

theorem failure_iff (E : CohenExtension.{0}) :
    ¬ ExactSpectrum E.extension ↔
      ∃ p, Prime E.extension p ∧ NamedObstruction E p := by
  let N := E.extension
  obtain ⟨k,hk,_⟩ := successor_bound E
  obtain ⟨X,u,h⟩ := spectrum_map E hk
  have hi := omegaTwo_infinite N
  have le := N.laws.K_spec.1.1.1.1 _ (two_lt_K N)
  constructor
  · intro no
    have fail : ¬ PrimeThreshold N k u := fun v => no ((threshold_iff E hk h).mp v)
    unfold PrimeThreshold at fail
    obtain ⟨p,bad⟩ := Classical.not_forall.mp fail
    have hp : Prime N p := Classical.byContradiction fun e => bad (fun v => (e v).elim)
    have a := h.least N.omegaTwo p ⟨hi,le,.inr hp⟩
    rw [mode_prime hp] at a
    obtain ⟨A,eq,c⟩ := a.2.1
    have lt : N.mem (N.app u (N.ordered N.omegaTwo p)) k :=
      ((N.mem_succ _ _).mp (h.graph.2 _ ((h.domain _).mpr
        ⟨N.omegaTwo,p,rfl,hi,le,.inr hp⟩)).1).resolve_right (fun e => bad fun _ => e)
    have smallerList := below_next (M := N) hk
      (c := A.index) (fun z => smaller (M := N) hk.1 lt
        (trans (M := N) z (small_of_equinum (M := N) eq)))
    exact ⟨p,hp,obstruction_of_cover E A smallerList c⟩
  · rintro ⟨p,hp,A,_,_,_,_,size,cov,_⟩ exactSpec
    have val := (threshold_iff E hk h).mpr exactSpec p hp
    have m := h.least N.omegaTwo p ⟨hi,le,.inr hp⟩
    rw [mode_prime hp,val] at m
    exact smaller (M := N) hk.1 hk.2.1 (trans (M := N) (m.2.2 A cov) size)

end IU16410.Spectrum
