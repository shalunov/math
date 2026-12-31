import Edge.Rigid.Swaps
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

open Alt

def KernelAct (n : N M) (f g : Fn M) :=
  ∃ i, i < order n ∧ f i = 0 ∧ ∀ j, act n i j = g j

theorem kernel_set (n : N M) (a : Inside f) :
    ∃ W, ∀ g : Fn M, IU823FO.Table W g ↔ KernelAct n f g := by
  have d : D (base M) (fun z => KernelAct n f (val M z)) := by
    apply D.exN
    let i := Num.norm (V.last (base M))
    let j := Num.norm (V.last (base M).up)
    exact (i.lt (Num.const _)).and ((((FnV.fixed a).call i).eq (Num.const 0)).and
      (D.allN ((actD (Num.const n) i.up j).eq ((FnV.rd (V.root _)).up.up.call j))))
  obtain ⟨W,u⟩ := sep (M.power (M.power (M.power M.omega))) d
  refine ⟨W,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,h⟩
    exact h.fun_eq ▸ ((u z).mp m).2
  rintro ⟨x,l,t,e⟩
  have z : Inside g := funext e ▸ act_inside _ _
  obtain ⟨y,h⟩ := z
  exact ⟨y,(u y).mpr ⟨graph_bound h,by rw [h.fun_eq];exact ⟨x,l,t,e⟩⟩,h⟩

/-- Every internally coded character on the literal alternating alphabet
of any model order has trivial image in the tested prime cycle. -/
theorem alternating_zero (a : Prime q) (b : PrimeRow.six M < q) (v : 1 < n)
    (c : Character (order n) q (mul n) f) (m : i < order n) : f i = 0 := by
  obtain ⟨W,w⟩ := kernel_set n c.inside
  obtain ⟨y,u,t,e⟩ := units v
  have d := c.unit u (e _ u).1
  have l : IU823FO.Table W (act n i) := by
    apply even_act v m W ((w _).mpr ⟨y,u,d,t⟩)
    intro g z j k r s j' k' h r' s' h'
    obtain ⟨x,p,y₀,g'⟩ := (w g).mp z
    obtain ⟨l,L,q₀⟩ := pair_step v u j' k' h r' s' h'
    have A (i) : act n l i = τ j k (τ r s i) := by rw [← q₀,t]
    have Z : f l = 0 := by
      apply short_zero a b v c L
      rcases short h h' with z|z
      · exact .inl fun i => by rw [A,A];exact z i
      exact .inr fun i => by rw [A,A,A];exact z i
    have R := mul_spec v p L
    refine (w _).mpr ⟨_,R.1,?_,fun i => by rw [← R.2,A,g']⟩
    rw [c.add p L,Z,cyc_zero (c.bound p),y₀]
  obtain ⟨x,p,h,e'⟩ := (w _).mp l
  rw [←faithful v _ _ p m e',h]

end Edge.Rigid
