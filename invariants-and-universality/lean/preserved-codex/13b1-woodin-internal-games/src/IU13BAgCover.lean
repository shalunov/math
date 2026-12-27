import IU13BAgUncountable

/-! Transfer the uncountable set of successful indices to an internal
set of distinct successful inputs on the chosen closed piece. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Dyad Line.Intervals
universe u
variable {M : ZFCModel.{u}} {T I t r : M.obj} {L : Line M}

theorem SequenceCover.piece (seq : SequenceCover M T) : PieceAgreement M T := by
  intro D sub size f m
  obtain ⟨P,p,read⟩ := enumerate size sub m
  obtain ⟨K,H,U,k,h,z,big,hit⟩ := seq.one p
  obtain ⟨E,e⟩ := coincidence_set sub m h.1
  obtain ⟨Y,a⟩ := M.cut E (M.env K) (fun s => M.mem (s 0) (s 1)) (by int16410)
  change ∀ x, M.mem x Y ↔ M.mem x E ∧ M.mem x K at a
  refine ⟨K,H,Y,k,h,z,?_,?_⟩
  · intro x hx
    obtain ⟨u,v⟩ := (a x).mp hx
    obtain ⟨w,q⟩ := (e x).mp u
    exact ⟨w,v,q⟩
  · obtain ⟨R,q⟩ := M.relate U Y (M.env P)
      (fun s => ∃ y, Entry M (s 2) (s 0) (s 1) y)
      (by apply ZFCModel.D.some; apply entry_code)
    change M.Rel U Y R (fun i x => ∃ y, Entry M P i x y) at q
    intro small
    apply big
    refine ZFCModel.trans (disjoint_codes q ?_ ?_) small
    · intro i hi
      obtain ⟨x,y,l,mx,w⟩ := hit i hi
      obtain ⟨d,g⟩ := read _ _ _ l
      exact ⟨x,(a _).mpr ⟨(e _).mpr ⟨d,(map_at h.1 w).trans g.symm⟩,mx⟩,y,l⟩
    · rintro i j x _ _ _ ⟨y,u⟩ ⟨v,w⟩
      exact p.distinct i j x y v u w

theorem SequenceCover.both (seq : SequenceCover M T)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (seg : Segment M L.X L.order L.z L.o I) (sp : Subspace M I t r) :
    Agreement M (M.power M.omega) T ∧ Agreement M I r :=
  seq.piece.both ct l top seg sp

end IU13B.ModelBT.Wadge.Rank
