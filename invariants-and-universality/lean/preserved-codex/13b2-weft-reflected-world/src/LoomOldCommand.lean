import LoomOldFault
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

theorem position_old (e : Inclusion V E) (d : Grid V π) (z i j n m : V.obj) :
    Position E (e.j π) (e.j z) (e.j i) (e.j j) (e.j n) (e.j m) ↔ Position V π z i j n m := by
  have a (u v t) : Address E (e.j π) (e.j u) (e.j v) (e.j t) ↔ Address V π u v t := by
    rw [address_iff,address_iff,←e.ordered,e.graph]
  constructor
  · rintro ⟨x,y,b,c,f⟩
    obtain ⟨_,_,l,w,_⟩ := pair_origin e d.choose_spec.2.1 (address_iff.mp f)
    obtain ⟨u,v,_,_,rfl⟩ := (d.choose_spec.1 _).mp (pair_domain d.choose_spec.2.1 l).1
    rw [e.ordered] at w
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) w.symm
    exact ⟨_,_,(a _ _ _).mp b,(a _ _ _).mp c,(a _ _ _).mp f⟩
  rintro ⟨x,y,b,c,f⟩
  exact ⟨_,_,(a _ _ _).mpr b,(a _ _ _).mpr c,(a _ _ _).mpr f⟩

theorem commands_up (e : Inclusion V E) (d : Grid V π) (v : Valid V p) (h : PairOK W s H)
    (m : Numbering V B k) (c : Commands V V.omega (C V) V.empty V.one π k p s H r) :
    Commands E E.omega (C E) E.empty E.one (e.j π) (e.j k) (e.j p) (e.j s) (e.j H) (e.j r) := by
  obtain ⟨l,z,b⟩ := c
  obtain ⟨_,_,_,w⟩ := asMap v
  refine ⟨e.j l,⟨?_,?_⟩,?_⟩
  · intro x y t
    obtain ⟨_,_,a,rfl,rfl⟩ := pair_origin e w t
    obtain ⟨_,i,g⟩ := z.1 _ _ a
    exact ⟨_,(digit e _).mpr ⟨_,i,rfl⟩,(e.graph _ _ _).mpr g⟩
  · intro x y i a a' q₁ q₂ p₁ p₂
    obtain ⟨x₀,_,t,rfl,rfl⟩ := pair_origin e w q₁
    obtain ⟨_,_,u,rfl,rfl⟩ := pair_origin e w q₂
    have back : ∃ j, e.j j = i := by
      obtain ⟨d₀,k,d₁⟩ := (e.members _ _).mp p₁
      have q : E.mem (E.pair (e.j x₀) i) (e.j d₀) := by
        rw [d₁]
        exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
      obtain ⟨u₀,_,f⟩ := (e.members _ _).mp q
      have r₀ : E.mem i (e.j u₀) := by
        rw [f]
        exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
      obtain ⟨j,_,e₀⟩ := (e.members _ _).mp r₀
      exact ⟨j,e₀⟩
    obtain ⟨j,rfl⟩ := back
    obtain ⟨rfl,rfl⟩ := z.2 _ _ _ _ _ t u ((e.graph _ _ _).mp p₁) ((e.graph _ _ _).mp p₂)
    exact ⟨rfl,rfl⟩
  intro u i j n a t y f
  obtain ⟨_,a₀,rfl⟩ := (digit e _).mp a
  obtain ⟨_,t₀,rfl⟩ := (digit e _).mp t
  obtain ⟨_,y₀,rfl⟩ := (digit e _).mp y
  obtain ⟨_,f₀,rfl⟩ := (digit e _).mp f
  refine (transferEx e (fun _ => position_old e d _ _ _ _ _)).trans ((b _ _ _ _ a₀ t₀ y₀ f₀).trans ?_)
  have o : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  unfold Instruction
  rw [←e.zero,←o,transferEq,transferEq]
  refine or_congr (and_congr_right fun _ => (transferEx e (fun v => e.graph k v _)).symm)
    (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨_,_,i,a,b⟩
    exact ⟨_,_,(e.graph _ _ _).mpr i,(e.graph _ _ _).mpr a,(fault_old e h m _ _ _ _).mpr b⟩
  rintro ⟨_,_,i,a,b⟩
  obtain ⟨_,_,j,rfl,rfl⟩ := pair_origin e w i
  exact ⟨_,_,j,(e.graph _ _ _).mp a,(fault_old e h m _ _ _ _).mp b⟩

end IU13B2.Dyadic.InternalTree.Loom
