import CyclicBounded1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

def Plus (K : Point G → Prop) (x y : Point G) :=
  ∃ i j : V.N, K (y * delta x i j)

theorem plus_group (g : Abelian G) (b : Group K') (x : Point G) : Group (Plus K' x) := by
  refine ⟨?_,⟨0,0,by simpa [delta] using b.one⟩,?_,?_⟩
  · intro _ _ _ u
    unfold Plus delta
    apply DP.exN
    apply DP.exN
    apply b.1
    exact u.up.up.mul (by expo1636)
  · rintro a z ⟨i,j,h⟩ ⟨m,n,k⟩
    exact ⟨i+m,j+n,by rw [delta_plus g];exact b.times h k⟩
  rintro a ⟨i,j,h⟩
  exact ⟨j,i,by rw [delta_inv g];exact b.inv h⟩

theorem plus_le (g : Abelian G) (b : Group B') (u : Included K' B') (x : Point G) :
    Included (Hull (Insert K' x)) (Plus B' x) := by
  refine hull_le (plus_group g b x) ?_
  rintro y (e|rfl)
  · exact ⟨0,0,by simpa [delta] using u _ e⟩
  exact ⟨0,1,by simpa [delta] using b.one⟩

theorem Group.difference (b : Group K') (h : K' x') (i j : V.N) : K' (Exponents.delta x' i j) :=
  b.times (b.pow h i) (b.inv (b.pow h j))

theorem Group.close (b : Group K') (u : K' (delta x' i' j')) (e : ∀ n, K' (power x' n) → n=0) :
    i'=j' := by
  rcases le_total j' i' with h|h
  · obtain ⟨k,rfl⟩ := N.gap h
    rw [add_comm,delta_gap] at u
    rw [e _ u,add_zero]
  obtain ⟨k,rfl⟩ := N.gap h
  have t := b.inv u
  rw [←delta_swap,add_comm,delta_gap] at t
  rw [e _ t,add_zero]

theorem Group.peel (b : Group B') (u : Included K' B')
    (k : B' y') (h : Plus K' x' y')
    (e : ∀ n, B' (power x' n) → n=0) : K' y' := by
  obtain ⟨i,j,f⟩ := h
  have v := b.times (b.inv k) (u _ f)
  rw [inv_mul_cancel_left] at v
  have r := b.close v e
  rwa [r,delta,mul_inv_cancel,mul_one] at f

def Free (K : Point G → Prop) :=
  ∀ x, K x → ∀ n, Hull (Without K x) (power x n) → n=0

theorem Free.independent (f : Free K') : Independent K' := by
  intro x a n u
  rw [f _ a n u,start]

theorem Free.insert (g : Abelian G) (d : Definable K') (f : Free K')
    (e : ∀ n, Hull K' (power x' n) → n=0) : Free (Insert K' x') := by
  intro y b n r
  by_cases m : y=x'
  · subst y
    exact e n (mono (K':=Without (Insert K' x') x') (fun _ p => p.1.resolve_right p.2) _ r)
  have k := b.resolve_right m
  have v : Hull (Insert (Without K' y) x') (power y n) := by
    refine mono (K':=Without (Insert K' x') y) ?_ _ r
    rintro z ⟨c,w⟩
    exact c.elim (fun u => .inl ⟨u,w⟩) Or.inr
  have a := hull_group (withoutD d y)
  have p := plus_le (K':=Without K' y) g a (fun _ s => seed s) _ _ v
  have h := hull_group d
  exact f _ k n (h.peel (mono (fun _ u => u.1)) (h.pow (seed k) n) p e)

end Cyclic
end Interval
end IU1636.Relative
