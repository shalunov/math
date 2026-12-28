import ExponentsAdjoin1636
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

def Period (R : Point G → Point H → Prop) (x : Point G) (d : V.N) :=
  Defined R (power x d) ∧ ∀ i, Defined R (power x i) → ∃ k : V.N, i = d*k

theorem divide {d : V.N} (hd : 0 < d) (i : V.N) :
    ∃ r : V.N, r < d ∧ ∃ a : V.N, i=d*a+r := by
  rcases (N.next_le_iff.mpr hd).eq_or_lt with e|e
  · exact ⟨0,hd,i,by rw [←e,add_zero];exact (one_mul i).symm⟩
  obtain ⟨r,l,a,h⟩ := (IU16410.Modulus.mk d e).divide i
  exact ⟨r,l,a,by rw [mul_comm d];exact h⟩

theorem Plane.period (m : Formula R') (h : Plane R') (x : Point G) :
    ∃ d : V.N, Period R' x d := by
  by_cases n : ∃ i : V.N, 0 < i ∧ Defined R' (power x i)
  · have dp : DP (singleC V) (fun t => 0 < N.read V t ∧ Defined R' (power x (N.read V t))) := by
      apply DP.both
      · expo1636
      unfold Defined
      apply IU16410.DP.exG
      exact m (by expo1636) (by expo1636)
    obtain ⟨S,s⟩ := V.defineSet V.omega _ dp
    have spec (i : V.N) : V.mem i.val S ↔ 0 < i ∧ Defined R' (power x i) := by
      simpa only [N.read_val,and_iff_right i.nat] using s i.val
    obtain ⟨i,b⟩ := n
    obtain ⟨t,a,f⟩ := V.laws.foundation S (nonempty_set ((spec i).mpr b))
    let d := N.mk t ((s _).mp a).1
    obtain ⟨p,u⟩ := (spec d).mp a
    refine ⟨d,u,?_⟩
    obtain ⟨y,k⟩ := u
    rintro j ⟨z,g⟩
    obtain ⟨r,l,q,w⟩ := divide p j
    rw [w,add,mul] at g
    have v := h.2.1 _ _ _ _ (h.2.2 _ _ (h.pow m k q)) g
    rw [inv_mul_cancel_left] at v
    have o : r=0 := by
      by_contra t
      exact f _ l ((spec r).mpr ⟨N.pos t,_,v⟩)
    exact ⟨q,by rw [w,o,add_zero]⟩
  refine ⟨0,⟨1,by rw [start];exact h.1⟩,fun i e => ⟨0,?_⟩⟩
  rw [zero_mul]
  exact Classical.byContradiction (fun u => n ⟨i,N.pos u,e⟩)

theorem Period.respects (m : Formula R') (h : Plane R') (s : Single R')
    (e : Period R' x' i') (a : R' (power x' i') (power u' i')) : Respects R' x' u' := by
  intro i b w
  obtain ⟨k,rfl⟩ := e.2 _ ⟨_,w⟩
  rw [mul] at w ⊢
  exact h.equal s w (h.pow m a k)

theorem Plane.extend (m : Formula R') (h : Plane R') (s : Single R')
    (v : Divisible H) (x : Point G) : ∃ u : Point H, Respects R' x u := by
  obtain ⟨d,e⟩ := h.period m x
  by_cases a : d=0
  · subst d
    exact ⟨1,e.respects m h s (by rw [start,start];exact h.1)⟩
  obtain ⟨y,f⟩ := e.1
  obtain ⟨z,r⟩ := v _ (N.pos a) y
  exact ⟨z,e.respects m h s (by rw [r];exact f)⟩

end Exponents
end Interval
end IU1636.Relative
