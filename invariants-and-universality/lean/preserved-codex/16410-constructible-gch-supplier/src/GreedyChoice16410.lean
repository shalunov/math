import GreedyAbsoluteness16410
import GreedyBirth16410
/-! One uniformly first-order relation on constructible objects. Its
restrictions are constructible wellorders even when the minimality test
ranges over all ambient-model subsets. The ordinal isomorphisms are
actual constructible maps on the original carrier. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Construct
open ZFCModel Test GreedyOrder

theorem constructible_wellordering (M : ZFCModel.{0}) :
    ∃ less : Obj M → Obj M → Prop,
      (∀ x y : Nat, Test M (fun s => less (s x) (s y))) ∧
      ∀ X : Obj M, ∃ r i f : Obj M, WOrder M X.val r.val ∧
        M.Ordinal i.val ∧ M.Map f.val X.val i.val ∧ M.InjOn f.val X.val ∧
        M.Onto f.val X.val i.val ∧ ∀ x y : Obj M, mem M x X → mem M y X →
          (hit M r x y ↔ less x y) ∧
          (less x y ↔ M.mem (M.app f.val x.val) (M.app f.val y.val)) := by
  obtain ⟨R,t,h⟩ := literal_order M
  obtain ⟨less,u,l⟩ := coherent_order R t h (test_litL M)
  refine ⟨less,u,fun X => ?_⟩
  obtain ⟨a,o,m⟩ := X.2
  obtain ⟨r,g,w,d⟩ := l a o
  let p : Obj M := ⟨r,g⟩
  have sub := L_trans o X.val m
  have c : IWOrder M X.val p.val := w.on_subset sub
  obtain ⟨i,f,b,j,k,n,e⟩ := IWOrder.ordinal_graph (A := X) (r := p) c
  refine ⟨p,i,f,c.absolute X.2 g,b,j,k,n,fun x y v z => ?_⟩
  have eq := d x y (sub _ v) (sub _ z)
  exact ⟨eq,eq.symm.trans (e _ _ v z)⟩

theorem order_producer (M : ZFCModel.{0}) (x : Obj M) :
    ∃ i : Obj M, M.Ordinal i.val ∧ equiL M x.val i.val := by
  obtain ⟨_,_,h⟩ := constructible_wellordering M
  obtain ⟨_,i,f,_,o,m,j,k,_⟩ := h x
  exact ⟨i,o,f.val,f.2,m,j,k⟩

end IU16410.Construct
