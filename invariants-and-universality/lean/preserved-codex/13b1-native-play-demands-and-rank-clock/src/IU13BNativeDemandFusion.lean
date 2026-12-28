import IU13BViewsMeasures
import IU13BNativeCommonDemands
import IU13BNativeIndexFamily
set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.Views.Native
open IU16410 IU16410.ZFCModel IU13B1.Views IU13B1.Towers IU13B1.Projection
open IU13B1.Derived IU13B1.Large

variable {M : ZFCModel.{0}} {κ μ T P D η I Z E N Pfx Q : M.obj}

/-- One internally small family of actual signed board rows of possibly
different internal arities. This subsumes multiple rows at one arity,
rather than just the original `Bundle.common` for one prescribed view
at each stage. Witness sets, and the resulting common set, are coded in
the very same membership model. -/
theorem common_demand_family (B : Bundle M κ μ T P D η)
    (ultra : Ultra M κ μ) (small : M.mem I κ)
    (boards : M.Map Z I T) (events : M.Map E I (M.power D))
    (lengths : M.Map N I M.omega)
    (exactLength : ∀ i, M.mem i I → Length M (M.app Z i) (M.app N i))
    (large : ∀ i, M.mem i I → M.atPair η (M.app Z i) (M.app E i)) :
    ∃ X, M.mem X μ ∧ ∀ i, M.mem i I →
      ∀ y, Rising M y (M.app N i) X → M.atPair (M.app E i) (M.app Z i) y := by
  obtain ⟨_,r⟩ := M.relate I μ (push Z (push E (M.env N)))
    (fun s => ∃ z e n, M.atPair (s 2) (s 0) z ∧ M.atPair (s 3) (s 0) e ∧
      M.atPair (s 4) (s 0) n ∧ ∀ y, Rising M y n (s 1) → M.atPair e z y)
    (by unfold Rising; sets16410)
  change M.Rel I μ _ (fun i X => ∃ z e n, M.atPair Z i z ∧ M.atPair E i e ∧
    M.atPair N i n ∧ ∀ y, Rising M y n X → M.atPair e z y) at r
  obtain ⟨_,X,_,hX,recv⟩ := common_internal_demands ultra small r (fun i hi => by
    have rz := boards.2 _ hi
    have re := events.2 _ hi
    have rn := lengths.2 _ hi
    obtain ⟨X,hX,p⟩ :=
      (B.row rz.1 (exactLength _ hi) ((M.laws.power_spec _ _).mp re.1)).mp (large _ hi)
    exact ⟨X,hX,_,_,_,rz.2,re.2,rn.2,p⟩) (fun i X Y _ sub g => by
      obtain ⟨z,e,n,pz,pe,pn,p⟩ := g
      exact ⟨z,e,n,pz,pe,pn,fun _ hy => p _ (hy.weaken sub)⟩)
  refine ⟨X,hX,fun i hi y hy => ?_⟩
  obtain ⟨z,e,n,pz,pe,pn,p⟩ := (recv i hi).2.2
  rw [map_at events pe,map_at boards pz]
  exact p y ((map_at lengths pn) ▸ hy)

/-- Certified local rows are jointly realized by one original long rising
assignment and one internal graph of its literal inverse restrictions.
The family is coded in the model and need not be a single list of clock
views. Compatibility for every inclusion of index restrictions is derived
from the single common assignment, not assumed of any chosen branch. -/
theorem fuse_demand_family (B : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (ultra : Ultra M κ μ) (small : M.mem I κ)
    (omega : M.mem M.omega κ)
    (boards : M.Map Z I T) (events : M.Map E I (M.power D))
    (lengths : M.Map N I M.omega) (layouts : M.Map Pfx I Q)
    (exactLength : ∀ i, M.mem i I → Length M (M.app Z i) (M.app N i))
    (large : ∀ i, M.mem i I → M.atPair η (M.app Z i) (M.app E i))
    (index : ∀ i, M.mem i I → Rising M (M.app Pfx i) (M.app N i) κ) :
    ∃ X a V b, M.mem X μ ∧ Rising M a κ X ∧ M.Product κ X V ∧
      M.Map b I (M.power V) ∧
      (∀ i, M.mem i I → Rising M (M.app b i) (M.app N i) X ∧
        Change M a (M.app Pfx i) (M.app b i) ∧
        M.atPair (M.app E i) (M.app Z i) (M.app b i)) ∧
      (∀ i j k, M.mem i I → M.mem j I → M.mem k (M.app N i) → M.mem k (M.app N j) →
        M.app (M.app Pfx i) k = M.app (M.app Pfx j) k →
        M.app (M.app b i) k = M.app (M.app b j) k) ∧
      ∀ i j, M.mem i I → M.mem j I → M.sub (M.app Pfx i) (M.app Pfx j) →
        M.sub (M.app b i) (M.app b j) := by
  obtain ⟨X,hX,good⟩ := common_demand_family B ultra small boards events lengths exactLength large
  obtain ⟨a,ar⟩ := long o ultra hX
  obtain ⟨V,b,prod,bm,row,overlap,inc⟩ := index_family o omega ar lengths layouts index
  exact ⟨X,a,V,b,hX,ar,prod,bm,fun i hi => ⟨(row i hi).1,(row i hi).2,
    good i hi _ (row i hi).1⟩,overlap,inc⟩

end IU13B1.Views.Native
