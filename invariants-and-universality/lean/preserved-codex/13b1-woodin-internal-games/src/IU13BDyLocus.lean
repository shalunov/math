import IU13BDyTrace

namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

theorem inter_borel (s : SigmaOn M I B) (d : M.mem D B) (h : M.mem K B) :
    ∃ W, M.mem W B ∧ ∀ x, M.mem x W ↔ M.mem x D ∧ M.mem x K := by
  obtain ⟨A,a',e⟩ := s.compl _ d
  obtain ⟨C,c',k⟩ := s.compl _ h
  obtain ⟨U,u',j'⟩ := sum_borel s a' c'
  obtain ⟨W,w,q'⟩ := s.compl _ u'
  refine ⟨W,w,fun x => ?_⟩
  rw [q',j',e,k]
  exact ⟨fun z => ⟨Classical.byContradiction fun no => z.2 (.inl ⟨z.1,no⟩),
    Classical.byContradiction fun no => z.2 (.inr ⟨z.1,no⟩)⟩,
    fun z => ⟨s.sets _ d _ z.1,fun p' => p'.elim (fun m => m.2 z.1) (fun m => m.2 z.2)⟩⟩

theorem graph_trace (e : Expansion L I J F f) (top : ∀ U, M.mem U t ↔ L.Open U)
    (s : Subspace M I t r) (b' : Generated M I r B)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U) (c' : Generated M (M.power M.omega) T C)
    (k : Closed M (M.power M.omega) T K) (h : Continuous M (M.power M.omega) T g)
    (zero : ∀ x, M.mem x K → Eventually M M.omega x → M.app g x = M.empty)
    (test : Tests M I r B A) :
    ∃ W, M.mem W C ∧ ∀ x, M.mem x W ↔ M.mem x K ∧
      M.atPair A (M.app f x) (M.app f (M.app g x)) := by
  obtain ⟨v,m,j'⟩ := zero_extend e top s ct k h zero
  obtain ⟨U,u',w⟩ := test _ m
  obtain ⟨V,v',d⟩ := pull c' b' (continuous e top s ct) u'
  obtain ⟨W,p',q'⟩ := inter_borel c'.sigma (closed_borel c' k) v'
  refine ⟨W,p',fun x => (q' _).trans (and_congr_right ?_)⟩
  intro hx
  rw [d,w,j' _ hx]
  exact ⟨fun n => n.2.2,fun n => ⟨k.1 _ hx,(e.map.2 _ (k.1 _ hx)).1,n⟩⟩

end IU13B.ModelBT.Line.Dyad
