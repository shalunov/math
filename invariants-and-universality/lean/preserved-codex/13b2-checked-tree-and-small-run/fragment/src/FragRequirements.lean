import FragPackets
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

def Requirements (V : ZFCModel.{0}) (A : V.obj) :=
  (∀ p, V.mem p A → Valid V p → ∃ B, V.mem B A ∧ Decider V (pres V).carrier p B) ∧
  (∀ x, V.mem x A → V.mem x (C V) → ∃ B, V.mem B A ∧ HitSet V (pres V).carrier x B) ∧
  (∀ p B, V.mem p A → V.mem B A → Valid V p → DenseIn V (pres V).carrier B →
    ∃ q, V.mem q A ∧ V.mem q B ∧ V.sub p q)

theorem requirements (h : Universe V k χ H) (m : V.mem (pres V).carrier H) :
    Enough V H (Requirements V) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  let P := (pres V).carrier
  obtain ⟨_,b⟩ := V.relate T H (V.env P)
    (fun e => ∃ p, e 0 = V.ordered p p ∧ Decider V (e 2) p (e 1))
    (by unfold Decider Clash Witness; int16410)
  obtain ⟨_,c⟩ := V.relate T H (V.env P)
    (fun e => ∃ x, e 0 = V.ordered x x ∧ HitSet V (e 2) x (e 1))
    (by unfold HitSet Has; int16410)
  obtain ⟨_,d⟩ := V.relate T H (V.env P)
    (fun e => ∃ p B, e 0 = V.ordered p B ∧ V.mem (e 1) B ∧ V.sub p (e 1))
    (by int16410)
  apply ((collect t b).both ((collect t c).both (collect t d))).apply
  rintro A s ⟨w,y,z⟩
  refine ⟨?_,?_,?_⟩
  · intro p a _
    obtain ⟨B,e⟩ := decider_set V P p
    have u := h.subset m (Y := B) (fun _ g => ((e _).mp g).1)
    obtain ⟨B',v,q,l,r⟩ := w p p a a ⟨_,u,p,rfl,e⟩
    have eq : p = q := (ordered_inj (M := V) l).1
    subst q
    exact ⟨_,v,r⟩
  · intro x a g
    obtain ⟨B,e,k⟩ := hit_dense g
    obtain ⟨B',v,q,l,r⟩ := y x x a a ⟨_,h.subset m k.1,x,rfl,e⟩
    have eq : x = q := (ordered_inj (M := V) l).1
    subst q
    exact ⟨_,v,r⟩
  intro p B a e u k
  obtain ⟨q,f,j⟩ := k.2 _ (((pres V).valid _).mpr u)
  obtain ⟨q',w',p',B',l,n⟩ := z p B a e ⟨_,h.transitive _ (s _ e) _ f,p,B,rfl,f,j⟩
  change V.ordered p B = V.ordered p' B' at l
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l
  exact ⟨_,w',n⟩

end IU13B2.Dyadic.Fragment
