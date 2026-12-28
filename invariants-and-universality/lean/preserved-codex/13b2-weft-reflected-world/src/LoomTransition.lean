import LoomFirstLoss
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}

theorem same_prefix (w : Bank13B2.Prefix V p i x) (k : Bank13B2.Prefix V p i y) :
    x = y := V.laws.ext _ _ (fun t => (w t).trans (k t).symm)

theorem transitions (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (h : Generic (internalOrder sys.iter.orderOn) G) (m : V.mem p P) :
    p ∈ G ↔ ∀ i, support V p i → ∀ x y, Bank13B2.Prefix V p i x →
      Bank13B2.Prefix V p (V.succ i) y → x ∈ G → y ∈ G := by
  have it := sys.iter
  refine ⟨fun b i l _ _ _ e _ => (support_test sys h m).mp b i l _ e,?_⟩
  intro d
  obtain ⟨S,f,_,a,k,r⟩ := cut_rows it m
  apply (support_test sys h m).mpr
  intro i l y py
  have w := (a i).mpr l
  rw [same_prefix py (r i w)]
  apply Classical.byContradiction
  intro b
  obtain ⟨j,t,u,n⟩ := first_loss M h k w b
  obtain ⟨_,_,bound,co⟩ := it.supports p m
  have j₀ := bound _ ((co j).mp ((a j).mp t))
  have oj := ord_mem V.laws.omegaTwo_spec.1.1 j₀
  obtain ⟨x,q⟩ := prefix_exists V p j
  have x₀ := (it.projections.restrict _ j₀ _ _ m q).1
  apply u
  apply d _ ((a j).mp t) _ _ q (r _ t)
  apply (support_test sys h x₀).mpr
  intro z c v g
  have e := prefix_early q _ c
  have s : V.sub (V.succ z) j := fun _ y =>
    ((V.mem_succ _ _).mp y).elim (oj.1 _ e _) (fun l => l ▸ e)
  obtain ⟨w,l⟩ := c
  have z₀ := (a z).mpr ⟨w,((restrict_pair q _ _).mp l).1⟩
  rw [same_prefix ((Bank13B2.shorten q s).mp g) (r _ z₀)]
  exact n z e z₀

end IU13B2.Dyadic.InternalTree.Loom
