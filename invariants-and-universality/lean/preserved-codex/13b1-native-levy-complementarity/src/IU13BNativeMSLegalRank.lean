import IU13BNativeMSCoherentUnion

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem legal_stage_rank_function {Y C N j θ h : M.obj}
    (hm : M.Map h N θ) (z : M.mem M.empty θ)
    (sub : M.sub C Y) (inN : ∀ a, M.mem a C → M.mem (M.ordered j a) N) :
    ∃ f, M.Map f Y θ ∧
      ∀ a, M.mem a C → M.app f a = M.app h (M.ordered j a) := by
  obtain ⟨R,r⟩ := M.relate Y θ (push C (push j (push h (M.env M.empty))))
    (fun s => (M.mem (s 0) (s 2) ∧ ∃ o, o = M.ordered (s 3) (s 0) ∧ M.atPair (s 4) o (s 1)) ∨
      (¬M.mem (s 0) (s 2) ∧ s 1 = s 5)) (by sets16410)
  change M.Rel Y θ R (fun a b =>
    (M.mem a C ∧ ∃ o, o = M.ordered j a ∧ M.atPair h o b) ∨ (¬M.mem a C ∧ b = M.empty)) at r
  obtain ⟨fm,p⟩ := r.map (by
    intro a ha
    by_cases ac : M.mem a C
    · have y := hm.2 _ (inN _ ac)
      refine ⟨_,y.1,.inl ⟨ac,_,rfl,y.2⟩,?_⟩
      rintro _ _ (⟨_,_,rfl,hv⟩|⟨hn,_⟩)
      · exact (map_at hm hv).symm
      · exact (hn ac).elim
    · exact ⟨_,z,.inr ⟨ac,rfl⟩,fun b _ h => h.elim (fun t => (ac t.1).elim) And.right⟩)
  refine ⟨R,fm,fun a ac => ?_⟩
  exact (p _ (sub _ ac)).elim (fun ⟨_,_,rfl,t⟩ => (map_at hm t).symm) (fun t => (t.1 ac).elim)

theorem ranked_positive_legal_extension {Y' C C' U' p f f' g h i j : M.obj}

    (sub : M.sub C' Y') (pos : M.mem C' U')
    (gLaw : ∀ a, M.mem a Y' → M.app g a = M.app f (M.app p a))
    (inOld : ∀ a, M.mem a C' → M.mem (M.app p a) C)
    (fr : ∀ a, M.mem a C → M.app f a = M.app h (M.ordered i a))
    (fr' : ∀ a, M.mem a C' → M.app f' a = M.app h (M.ordered j a))
    (rank : ∀ a, M.mem a C' →
      M.mem (M.app h (M.ordered j a)) (M.app h (M.ordered i (M.app p a)))) :
    MeasureLess M U' f' g := by
  refine ⟨C',pos,fun a ac => ?_⟩
  change M.mem (M.app f' a) (M.app g a)
  rw [gLaw _ (sub _ ac),fr _ (inOld _ ac),fr' _ ac]
  exact rank _ ac

end IU13B1.Large
