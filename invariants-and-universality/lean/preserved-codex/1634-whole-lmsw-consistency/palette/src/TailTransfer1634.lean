import TailSquare1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Tail
open Palette
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize Within Ranks rankAt ranks)
variable {e f l h n a b c : V.obj}
variable {P : Poset V} {G : Set V.obj} {o : V.obj}
open IU1634.Syntax.LMSW (Square)


theorem Book.transfer {D : Book V A} (e : Coded V P) (cc : Chain P V.omega)
    (s : ∀ p, P.valid p → V.mem p A) (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) {Z D₀ : g.Domain}
    (a : (carrier e g o).AtMost ((carrier e g o).power (inc g o V.omega)) (inc g o V.omegaTwo))
    (v : (model e g o z).Product ((carrier e g o).power (inc g o V.omega))
      ((carrier e g o).power (inc g o V.omega)) Z)
    (u : D.Reads P g o e z Z D₀) :
    Square (carrier e g o) ((carrier e g o).power (inc g o V.omega)) Z D₀ := by
  let E := model e g o z
  obtain ⟨dm,L,lm,read⟩ := u
  apply square_of_bits (V:=E) (B:=inc g o D.B) a v dm
  intro f
  obtain ⟨l,r,u,w,p⟩ := D.pages e cc s g o f
  obtain ⟨b,bm,t⟩ := lift_label e g h z u lm
  obtain ⟨c,cm,k⟩ := lift_label e g h z w lm
  refine ⟨_,_,bm,cm,?_⟩
  intro x y hx hy n hn
  obtain ⟨i,hi,rfl⟩ := (inc_members g h V.omegaTwo _).mp hx
  obtain ⟨j,hj,rfl⟩ := (inc_members g h V.omegaTwo _).mp hy
  obtain ⟨m,hm,rfl⟩ := (inc_members g h V.omega _).mp hn
  have r₁ := (p _ _ hi hj)
  have r₂ := read _ _ (ev_mem u hi) (ev_mem w hj) r₁.1 _ hm
  have ii : E.ordered (inc g o i) (inc g o j) = inc g o (V.ordered i j) :=
    (inc_ordered e g h i j).symm
  refine ⟨?_,by rw [ii]; exact (inc_mem e g h _ _).mpr (pair_of D.prod hi hj)⟩
  rw [t _ hi,k _ hj]
  unfold IU16410.Sets.atPair
  rw [ii]
  have nn : E.ordered (inc g o (V.ordered i j)) (inc g o m) =
      inc g o (V.ordered (V.ordered i j) m) := (inc_ordered e g h _ _).symm
  rw [nn]
  exact (r₁.2 _ hm).trans r₂.symm

theorem upper (a : Base V T) (e : Coded V P) (cc : Chain P V.omega)
    (s : OrderSize P V.omegaTwo) (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC) :
    (carrier e g o).AtMost ((carrier e g o).power (inc g o V.omega)) (inc g o V.omegaTwo) := by
  obtain ⟨C,d,n⟩ := s
  obtain ⟨Y,y⟩ := V.cartesian V.omega C
  obtain ⟨S,s⟩ := V.defineSet (V.power Y) (fun t => V.AtMost t V.omega)
    (DP.bound (DF.input _) (DF.const _ _))
  have v (t) : V.mem t S ↔ V.sub t Y ∧ V.AtMost t V.omega := by rw [s,V.laws.power_spec]
  have t := countable_family (inf_two V) a.2.1.2.2.1
    (product_low y (inf_two V) (sub_bound (inf_sub (inf_two V))) n) (S:=S) (fun _ => (v _).mp)
  apply bank_bound e g h z t
  intro f _
  obtain ⟨U,u,k,r⟩ := nice_table e cc (omegaInf V) (V.refl_bound _) d y g o f
  exact ⟨_,(v _).mpr ⟨u,k⟩,r⟩

theorem arithmetic (a : Base V T) (e : Coded V P) (cc : Chain P V.omega)
    (s : OrderSize P V.omegaTwo) (g : Generic P G) (h : o ∈ G)
    (z : (carrier e g o).ZFC)
    (l : (carrier e g o).AtMost (inc g o V.omegaTwo) ((carrier e g o).power (inc g o V.omega))) :
    Syntax.LMSW.Arithmetic (carrier e g o) := by
  let E := model e g o z
  obtain ⟨n,_,_,i,j⟩ := a.2.1
  have w := higher (inf_two V) n
  have r := sub_bound (n.1.1.1 _ n.2.1)
  have b := sub_bound (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1)
  have m : Chain P V.omegaTwo :=
    fun A k => IU16410.ZFCModel.trans (cc _ k) (sub_bound (inf_sub (inf_two V)))
  obtain ⟨C,c,d⟩ := id s
  have g₁ := chain_power e m (inf_two V) w r b j
    ⟨C,c,IU16410.ZFCModel.trans d r⟩ g h z
  exact ⟨_,inc_next e g h n (ccc_preserves e g h cc _ w),
    antisymm (M:=E) (upper a e cc s g h z) l,antisymm (M:=E) g₁ (power_lift e g h z (sym_bound i))⟩
end Tail
end
end IU1634.Native
