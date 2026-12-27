import FixedValues
/-! A ground graph recording just the labels on the commitments. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} {X a b K : V.obj}

def Restriction (V : ZFCModel.{0}) (a X K : V.obj) :=
  V.Map K X (C V) ∧ V.sub K a ∧
    (∀ x y, V.atPair K x y ↔ V.mem x X ∧ V.atPair a x y) ∧
    ∀ x, V.mem x X → V.app K x = V.app a x

theorem restricted (h : Fixed V a X) : ∃ K, Restriction V a X K := by
  obtain ⟨K,k⟩ := V.relate X (C V) (V.env a)
    (fun t => V.atPair (t 2) (t 0) (t 1)) (by int16410)
  change V.Rel X (C V) K (V.atPair a) at k
  obtain ⟨m,u⟩ := k.map (fun x hx => by
    obtain ⟨b,e,_⟩ := h.2 _ hx
    exact ⟨_,b,e,fun z _ q => h.1.2.1 _ _ _ q e⟩)
  refine ⟨K,m,?_,?_,fun x hx => h.1.2.1 _ _ _ (u x hx) (h.2 _ hx).2.1⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := m.1 _ hz
    exact u x hx
  · intro x y
    constructor
    · intro e
      obtain ⟨b,c⟩ := pair_domain m e
      exact ⟨b,(k.2 _ _ b c).mp e⟩
    · rintro ⟨b,c⟩
      exact (k.2 _ _ b (inputs h.1 c).2).mpr c

theorem Restriction.below (k : Restriction V a X K) (h : Fixed V a X)
    (l : Refines (first V) b a) : Restriction V b X K := by
  refine ⟨k.1,fun _ r => l.2.2 _ (k.2.1 _ r),?_,fun x hx =>
    (k.2.2.2 x hx).trans ((h.below l).2 x hx).1.symm⟩
  intro x y
  rw [k.2.2.1]
  refine ⟨fun r => ⟨r.1,l.2.2 _ r.2⟩,?_⟩
  rintro ⟨hx,e⟩
  have u := (h.2 _ hx).2.1
  have v : Valid V b := l.1
  have eq := v.2.1 _ _ _ e (l.2.2 _ u)
  exact ⟨hx,eq.symm ▸ u⟩

theorem Restriction.evaluates (k : Restriction V a X K) (h : Fixed V a X)
    (g : Generic (first V) G) (ha : a ∈ G) :
    let j := (emb g).j
    (Ext g).Map (j K) (j X) (C (Ext g)) ∧
    (Ext g).sub (j K) (F g) ∧
    ∀ z, (Ext g).mem z (j X) →
      (Ext g).atPair (F g) z ((Ext g).app (j K) z) ∧
      (Ext g).app (F g) z = (Ext g).app (j K) z := by
  let e := emb g
  have m := lift_map e k.1
  refine ⟨?_,?_,?_⟩
  · rw [← real_image g]
    exact m
  · intro t ht
    exact (f_members g t).mpr ⟨a,ha,(transferSub e _ _).mpr k.2.1 _ ht⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
    rw [lift_app e k.1 hx,k.2.2.2 _ hx]
    exact h.value g ha _ hx

end IU13B2.Dyadic.FixLabels
