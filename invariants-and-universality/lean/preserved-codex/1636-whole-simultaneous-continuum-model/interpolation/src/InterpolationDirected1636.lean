import InterpolationHull1636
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
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}

theorem succ_le (a : V.Ordinal i) (h : V.mem j i) : V.sub (V.succ j) i := by
  intro t m
  rcases (V.mem_succ _ _).mp m with p|rfl
  · exact a.1 _ h _ p
  exact h

theorem succ_succ (a : V.Ordinal i) (h : V.mem j i) : V.sub (V.succ j) (V.succ i) :=
  fun _ b => (V.mem_succ _ _).mpr (.inl (succ_le a h _ b))

theorem safe_union (o : V.Ordinal i) (a : V.Map f I P.X) (b : V.Map g J Q.X) (l : V.sub J I)
    (h : ∀ j, V.mem j i → Safe P Q (Hull P Q J f g (V.succ j))) :
    Safe P Q (Hull P Q J f g i) := by
  intro y p
  by_cases e : ∃ j, V.mem j i
  · let R := fun x y => ∃ j, V.mem j i ∧ Hull P Q J f g (V.succ j) x y
    have d : Internal2 V R := by
      intro _ _ _ _ c k
      exact DP.some ((DP.mem (DF.here _) (DF.const _ i)).both
        (hullDP P Q J f g (DF.here _).succ c.up k.up))
    have w (j) := Hull.stable (i:=V.succ j) P Q a b l
    have r : Stable P Q R := by
      obtain ⟨z,u⟩ := e
      refine ⟨?_,⟨z,u,(w z).2.1⟩,?_,?_⟩
      · rintro x y ⟨j,_,t⟩
        exact (w j).1 x y t
      · rintro x y u v ⟨j,t,c⟩ ⟨k,m,r⟩
        rcases o.2.2 _ _ t m with rfl|q|q
        · exact ⟨_,m,(w _).2.2.1 x y u v c r⟩
        · exact ⟨_,m,(w _).2.2.1 x y u v (c.mono (succ_succ (ord_mem o m) q)) r⟩
        exact ⟨_,t,(w _).2.2.1 x y u v c (r.mono (succ_succ (ord_mem o t) q))⟩
      rintro k x y n ⟨j,m,r⟩
      exact ⟨_,m,(w j).2.2.2 k x y n r⟩
    have c : Seeds V J f g i R := fun j m n =>
      ⟨j,m,Hull.seeds P Q J f g _ j ((V.mem_succ _ _).mpr (.inr rfl)) n⟩
    obtain ⟨j,m,t⟩ := p.le d r c
    exact h _ m _ t
  have t : Stable P Q (fun x y => x = P.O ∧ y = Q.O) := by
    refine ⟨?_,⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨P.zero,Q.zero⟩
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨P.right P.zero,Q.right Q.zero⟩
    rintro _ _ _ n ⟨rfl,rfl⟩
    exact ⟨P.sz n,Q.sz n⟩
  exact (p.le (fun z u => (DP.eq z (DF.const _ _)).both (DP.eq u (DF.const _ _))) t
    (fun j m _ => (e ⟨j,m⟩).elim)).2

end Interpolation
end Interval
end IU1636.Relative
