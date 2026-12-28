import ConjugationFiltering1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

theorem relabel (G : GroupCode V) (b : V.AtMost G.carrier V.omegaTwo) :
    ∃ Y N, V.mem (V.ordered Y N) (shelf V) ∧ Record V (V.ordered Y N) ∧
      Language.Hom V.toSets G.carrier G.mul Y N := by
  obtain ⟨Y,I,J,y,l⟩ := labels b
  have d : Represents V G.carrier G.mul (operation G V.empty) :=
    ⟨G.binary,fun _ _ a c => (productAt G a c).symm⟩
  obtain ⟨N,v,r⟩ := transport (Expansion.binary (ternary G) _) d.closed l
  have t := table_map.mpr v
  have m (x z) (a : V.mem x G.carrier) (c : V.mem z G.carrier) :
      V.productAt N (V.ev I x) (V.ev I z) = V.ev I (G.prod x z) :=
    (tableDF t (ev_mem l.map a) (ev_mem l.map c)).trans
      ((r.hom a c).symm.trans (congrArg (V.ev I) (productAt G a c)))
  obtain ⟨P,p,h⟩ := V.func Y Y (fun x => V.ev I (V.ev G.inv (V.ev J x))) (by cells1634) (by
    intro x a
    obtain ⟨i,k,rfl⟩ := l.onto _ a
    rw [l.undo _ k]
    exact ev_mem l.map (ev_mem G.unary k))
  have e (x) (a : V.mem x G.carrier) : V.app P (V.ev I x) = V.ev I (V.app G.inv x) := by
    rw [←ev_map p (ev_mem l.map a),h _ (ev_mem l.map a),l.undo _ a,ev_map G.unary a]
  have u : GroupOn V.toSets Y N (V.ev I G.id) P := by
    refine ⟨t,p,ev_mem l.map G.unit_mem,?_,?_,?_⟩
    · intro i j k a c f
      obtain ⟨x,hx,rfl⟩ := l.onto _ a
      obtain ⟨z,hz,rfl⟩ := l.onto _ c
      obtain ⟨w,hw,rfl⟩ := l.onto _ f
      rw [m _ _ hx hz,m _ _ hz hw,m _ _ (Point.pm (⟨x,hx⟩ : Point G) ⟨z,hz⟩) hw,
        m _ _ hx (Point.pm (⟨z,hz⟩ : Point G) ⟨w,hw⟩)]
      exact congrArg (V.ev I) (G.assoc x z w hx hz hw)
    · intro i a
      obtain ⟨x,hx,rfl⟩ := l.onto _ a
      rw [m _ _ G.unit_mem hx,m _ _ hx G.unit_mem,_root_.IU16410.GroupCode.prod,(G.unit_law x hx).1,(G.unit_law x hx).2]
      exact ⟨rfl,rfl⟩
    intro i a
    obtain ⟨x,hx,rfl⟩ := l.onto _ a
    have k := (G.unary.2 _ hx).1
    rw [e _ hx,m _ _ k hx,m _ _ hx k]
    exact ⟨congrArg (V.ev I) (G.inv_law _ hx).1,congrArg (V.ev I) (G.inv_law _ hx).2⟩
  have s := semi (group u)
  refine ⟨Y,N,stored s ?_ (record (group u)).2.1,record (group u),?_⟩
  · change V.sub (π₀ V (V.ordered Y N)) V.omegaTwo
    rw [π₀_pair]
    exact y
  exact (embedded G (group u)).mpr ⟨I,r⟩

end Conjugation
end Interval
end IU1636.Relative
