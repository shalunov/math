import IU13BLEarly

/-! Select parameters in the final model and freeze on an unbounded
family. A possibly new existential witness is captured via its graph
code, along with the two arguments. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection
variable {B A S α h P : M.obj}

theorem freeze_parameter (bank : Bank13B2.output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ α, M.mem α M.omegaTwo ∧ Occurs M B α u)
    (s : Stationary M S) (p : Pairing M h)
    (localCode : ∀ α, M.mem α S → ∃ r, FitsStage M M.omega B h k A α r) :
    ∃ r, real M r ∧ Defines M A (Hit M M.omega k r) := by
  obtain ⟨V,v⟩ := early_relation M S B h k A
  obtain ⟨r,X,hr,xs,far,correct⟩ := freeze_event bank s v (fun α hα => by
    obtain ⟨u,l⟩ := localCode α hα
    exact ⟨u,l.1,l⟩)
  have sub : M.sub X M.omegaTwo := fun _ h => s.1 _ (xs _ h)
  refine ⟨r,hr,fun x y hx hy => ?_⟩
  constructor
  · intro test
    obtain ⟨α,hα,i,j,_⟩ := three_early cover sub far hx hy hr
    obtain ⟨a,_,m,_,_,u⟩ := ((correct _ hα).2 _ _ i j).mp test
    exact ⟨a,m,u⟩
  · rintro ⟨a,m,u⟩
    obtain ⟨c,hc,b⟩ := bcode_exists p m
    obtain ⟨α,hα,i,j,g⟩ := three_early cover sub far hx hy hc
    exact ((correct _ hα).2 _ _ i j).mpr ⟨a,c,m,b,g,u⟩

end IU13B.ModelBT.Wadge.Projective
