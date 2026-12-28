import ExponentsVanishing1636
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
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}
variable {base valid clean : Point G → Point H → Prop}
variable {D' : Tree V} {T' : Circle V} {C' : Cube T'.G D'.nodes} {L' : Paths G}

theorem Order.mult (h : Order x' i') (a : 0 < i') (e : power x' j' = 1) :
    ∃ k : V.N, j' = i'*k := by
  obtain ⟨r,l,k,t⟩ := divide a j'
  rw [t,add,mul,h.1,unit,one_mul] at e
  exact ⟨k,by rw [t,h.2 r l e,add_zero]⟩

def Tracks (L : Paths G) (C : Cube T'.G D'.nodes) (x : Point G) (d : V.N)
    (z : Point C.H) :=
  power z d = 1 ∧ (∀ y, y ≠ x → Quiet L C y z) ∧
    ∀ i : V.N, Quiet L C x (power z i) → ∃ k : V.N, i = d*k

theorem band (L : Paths G) (C : Cube T'.G D'.nodes) (x : Point G)
    (μ : V.obj → Point T'.G) (d : InternalFn V (fun t => (μ t).v)) :
    ∃ z : Point C.H, (∀ n, C.get z (L.path x n) = μ (L.path x n)) ∧
      (∀ t, V.mem t D'.nodes → C.get z t = 1 ∨ C.get z t = μ t) ∧
      ∀ y, y ≠ x → Quiet L C y z := by
  let α (t : V.obj) := if t = L.path x (topN V t) then μ t else 1
  have f : InternalFn V (fun t => (α t).v) := by
    intro _ _ _ a
    unfold α
    simp only [apply_ite Point.v]
    exact branch (DP.eq a.up (L.df (DG.const _ x) (topD a.up))) (d a) (DF.const _ _)
  obtain ⟨z,m⟩ := C.assemble α f
  refine ⟨z,fun n => ?_,fun t e => ?_,fun y h => ?_⟩
  · rw [m _ (path_mem D' _ _ _)];unfold α;rw [L.depth,ite_eq_left rfl]
  · rw [m _ e];unfold α
    split
    · exact .inr rfl
    exact .inl rfl
  obtain ⟨k,p⟩ := L.apart h
  refine ⟨k,fun n l => ?_⟩
  rw [m _ (path_mem D' _ _ _)];unfold α;rw [L.depth,ite_eq_right (p n l)]

theorem marker (L : Paths G) (C : Cube T'.G D'.nodes) (x : Point G) (d : V.N) :
    ∃ z : Point C.H, Tracks L C x d z := by
  by_cases e : d = 0
  · subst d
    obtain ⟨f,_,g⟩ := T'.growing
    obtain ⟨z,m,_,q⟩ := band L C x (fun t => Point.read T'.G (V.ev f (topN V t).val))
      (fun a => (DG.read ((DF.const _ f).ev (topD a))).val)
    refine ⟨z,start z,q,?_⟩
    rintro i ⟨k,u⟩
    let n := max k i
    have t := u n (le_max_left _ _)
    rw [C.repeat_at (path_mem D' _ _ _),m,L.depth] at t
    exact ⟨0,by rw [zero_mul];exact (g n).2 i (N.lt_next_iff.mpr (le_max_right _ _)) t⟩
  have a := N.pos e
  obtain ⟨z,m,v,q⟩ := band L C x (fun _ => T'.mark 1 d a) (fun _ => DF.const _ _)
  refine ⟨z,C.ext ?_,q,?_⟩
  · intro t l
    rw [C.repeat_at l,C.one l]
    rcases v t l with h | h
    · rw [h,unit]
    rw [h]
    exact (T'.exact_order d a).1
  rintro i ⟨k,u⟩
  have t := u k le_rfl
  rw [C.repeat_at (path_mem D' _ _ _),m] at t
  exact (T'.exact_order d a).mult a t

end Exponents
end Interval
end IU1636.Relative
