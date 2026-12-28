import PairLayers

/-! The infinite square law for initial ordinals of M, including singular initials. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


theorem finite_below (h : FiniteOrdinal n) : n ∈ Ω := by
  have lt : n.rank < ω := by
    by_contra! k
    apply infinite_of_contains h.1 _ h
    intro x hx
    obtain ⟨α,ha,rfl⟩ := element hx
    rw [← rank_code h.1]
    exact order_code.mpr (ha.trans_le k)
  rw [← rank_code h.1]
  exact order_code.mpr lt

theorem finite_box (h : FiniteOrdinal b) : Finite {x : ZFSet.{u} // x ∈ prod b b} := by
  obtain ⟨k,rfl⟩ := (natural _).mp (finite_below h)
  let wrap (i : Fin k) := ord (i.val : Ordinal.{u})
  have inside (i : Fin k) : wrap i ∈ ord (k : Ordinal.{u}) :=
    order_code.mpr (Nat.cast_lt.mpr i.isLt)
  let p := fun t : Fin k × Fin k =>
    (⟨pair (wrap t.1) (wrap t.2),pair_mem_prod.mpr ⟨inside _,inside _⟩⟩ :
      {x // x ∈ prod (ord (k : Ordinal.{u})) (ord (k : Ordinal.{u}))})
  apply Finite.of_surjective p
  rintro ⟨z,hz⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
  have read {a} (ha : a ∈ ord (k : Ordinal.{u})) : ∃ i, wrap i = a := by
    obtain ⟨α,lt,rfl⟩ := element ha
    obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp (lt.trans (natCast_lt_omega0 k))
    exact ⟨⟨j,Nat.cast_lt.mp lt⟩,rfl⟩
  obtain ⟨i,rfl⟩ := read hx
  obtain ⟨j,rfl⟩ := read hy
  exact ⟨(i,j),rfl⟩

theorem no_finite_box (h : Relative.Infinite M n) (fin : FiniteOrdinal b)
    (k : Below M n (prod b b)) : False := by
  obtain ⟨f,_,inj⟩ := k
  have hnat := contains_omega h.1.1 h.2
  have pick (j : ℕ) : ∃ y : {x // x ∈ prod b b}, pair (ord (j : Ordinal.{u})) y.val ∈ f := by
    obtain ⟨y,hy,_⟩ := inj.1.2 _ (hnat (nat_in j))
    exact ⟨⟨y,(pair_mem_prod.mp (inj.1.1 hy)).2⟩,hy⟩
  choose F e using pick
  have one : Function.Injective F := by
    intro i j ij
    have u := e i
    rw [ij] at u
    exact Nat.cast_injective (ord_unique (inj.2 _ _ _ u (e j)))
  have := finite_box fin
  have := Finite.of_injective F one
  exact not_finite ℕ

theorem infinite_square (W : Space M) (H : Hyp M D L) (hm : n ∈ M)
    (inf : Relative.Infinite M n) : Below M (prod n n) n := by
  induction n using ZFSet.inductionOn with
  | _ n ih =>
    have o := inf.1.1
    obtain ⟨f,fm,go⟩ := layer_enum W H hm inf
    apply rev_index W (W.prod hm hm) (initial_index W hm inf) fm go.1
    intro a ha miss
    obtain ⟨t,tn,k⟩ := layer_small o (infinite_limit W hm inf) go ha miss
    obtain ⟨b,bn,init,g,gm,inj,_⟩ := cardinal_inside W hm o tn
    have bm := W.down hm bn
    have tm := W.down hm tn
    have r : Below M t b := ⟨g,gm,inj⟩
    have u := compose_injections W hm (W.prod tm tm) (W.prod bm bm)
      ⟨f,fm,k⟩ (times W tm bm tm bm r r)
    by_cases fin : FiniteOrdinal b
    · exact no_finite_box inf fin u
    exact inf.1.2 b bn (compose_injections W hm (W.prod bm bm) bm u (ih b bn bm ⟨init,fin⟩))

end ClosedSites.Shared
end
