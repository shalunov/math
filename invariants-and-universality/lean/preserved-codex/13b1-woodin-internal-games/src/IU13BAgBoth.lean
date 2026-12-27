import IU13BAgSection
import IU13BDyTrace

/-! The two agreement principles hold in the same model. The interval
test is continuous in the order topology through the extension of a
closed trace, even at a non-singleton binary fiber. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Dyad Line.Intervals
universe u
variable {M : ZFCModel.{u}} {L : Line M} {T I J F f g t r : M.obj}

theorem PieceAgreement.interval (piece : PieceAgreement M T) (s : Section L I J F f g)
    (top : ∀ U, M.mem U t ↔ L.Open U) (sp : Subspace M I t r)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U) : Agreement M I r := by
  intro D sub size h map
  obtain ⟨A,p,H,a,b,m,inj,k,eq⟩ := section_function s sub size map
  obtain ⟨K,G,Y,closed,cont,zero,hit,big⟩ := piece A a b H k
  obtain ⟨v,w,trace⟩ := zero_extend s.exp top sp ct closed cont zero
  obtain ⟨E,q⟩ := coincidence_set sub map w.1
  refine ⟨v,E,w,q,large_by_injection m inj (fun _ h' => (hit _ h').1) big ?_⟩
  intro x hx
  obtain ⟨xa,xk,e⟩ := hit x hx
  obtain ⟨px,hx'⟩ := eq x xa
  refine (q _).mpr ⟨(m.2 _ xa).1,?_⟩
  exact (congrArg (M.app v) px).trans
    ((trace _ xk).trans ((congrArg (M.app f) e).trans hx'))

theorem PieceAgreement.both (piece : PieceAgreement M T)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (seg : Segment M L.X L.order L.z L.o I) (sp : Subspace M I t r) :
    Agreement M (M.power M.omega) T ∧ Agreement M I r := by
  obtain ⟨_,_,_,_,s⟩ := Line.Dyad.construct l seg
  exact ⟨piece.cantor,piece.interval s top sp ct⟩

end IU13B.ModelBT.Wadge.Rank
