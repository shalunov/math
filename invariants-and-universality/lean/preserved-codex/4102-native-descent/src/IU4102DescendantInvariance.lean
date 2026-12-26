import IU4102CodeDescendants
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def LayerwiseSimulation (E D G n : V) : Prop :=
  ∀ S T, val D n S → val G n T → LayerSimulation E S T

def layerwiseSimulationF (E D G n : Nat) : F :=
  .all <| .all <| .imp (valF (D+2) (n+2) 1) <| .imp (valF (G+2) (n+2) 0)
    (layerSimulationF (E+2) 1 0)

theorem layerwiseSimulationS (s : Nat → V) (E D G n : Nat) :
    sat (layerwiseSimulationF E D G n) s ↔ LayerwiseSimulation (s E) (s D) (s G) (s n) := by
  simp only [layerwiseSimulationF,LayerwiseSimulation,sat,valS,layerSimulationS,push]

theorem descendantRunSimulation (H : ZF V) {w a L C E Q U z p q D G : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zz : void z) (domain : ∀ p, p ∈ U ↔ RankedCode C a p)
    (hD : DescendantRun w L U z p D) (hG : DescendantRun w L U z q G)
    (e : LayoutEquivalent E p q) :
    ∀ n, n ∈ w → LayerwiseSimulation E D G n := by
  refine stepInduction H hw (LayerwiseSimulation E D G)
    (layerwiseSimulationF 1 2 3 0) (push E (push D fun _ => G))
    (by intro; simp only [layerwiseSimulationS,push]) ?_ ?_
  · intro n _ nz S T ns nt
    have e' := emptyEq H nz zz
    subst n
    obtain ⟨S',zs,hs⟩ := hD.2.1
    obtain ⟨T',zt,ht⟩ := hG.2.1
    have eq := unique hD.1 zs ns
    have eq' := unique hG.1 zt nt
    subst S'; subst T'
    intro v vS
    have vp := ((hs v).mp vS).elim id id
    subst v
    exact ⟨q,(ht q).mpr (.inl rfl),e⟩
  · intro n m nw _ s ih S T ms mt
    obtain ⟨P,np⟩ := total hD.1 nw
    obtain ⟨Q,nt⟩ := total hG.1 nw
    exact childLayerSimulation H ha lad tw domain (typed hD.1 np).2 (typed hG.1 nt).2
      (hD.2.2 n m P S s np ms) (hG.2.2 n m Q T s nt mt) (ih P Q np nt)

def IsDescendant (D p : V) : Prop := ∃ n S, val D n S ∧ p ∈ S

def isDescendantF (D p : Nat) : F :=
  ex <| ex <| both (valF (D+2) 1 0) (.mem (p+2) 0)

theorem isDescendantS (s : Nat → V) (D p : Nat) :
    sat (isDescendantF D p) s ↔ IsDescendant (s D) (s p) := by
  simp only [isDescendantF,IsDescendant,exS,andS,valS,sat,push]

theorem descendantSet (H : ZF V) {w L U z p D : V} (hD : DescendantRun w L U z p D) :
    ∃ X : V, ∀ q : V, q ∈ X ↔ IsDescendant D q := by
  obtain ⟨X,hX⟩ := sep H U (IsDescendant D) (isDescendantF 1 0) (fun _ => D)
    (by intro; simp only [isDescendantS,push])
  exact ⟨X,fun q => (hX q).trans (and_iff_right_of_imp fun ⟨n,S,ns,qs⟩ =>
    (typed hD.1 ns).2 q qs)⟩

/-- Full finite unfolding respects equality of the original Q_a value.
Every descendant in either code has a same-rank equivalent descendant
in the other, without selecting representatives of the quotient. -/
theorem allDescendantsEquivalent (H : ZF V) {w a L C E Q U z p q D G X Y : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zz : void z) (domain : ∀ p, p ∈ U ↔ RankedCode C a p)
    (hD : DescendantRun w L U z p D) (hG : DescendantRun w L U z q G)
    (hX : ∀ p, p ∈ X ↔ IsDescendant D p) (hY : ∀ q, q ∈ Y ↔ IsDescendant G q)
    (pr : p ∈ U) (e : LayoutEquivalent E p q) :
    LayerSimulation E X Y ∧ LayerSimulation E Y X := by
  have forward {D G X Y p q : V} (hD : DescendantRun w L U z p D) (hG : DescendantRun w L U z q G)
      (hX : ∀ p, p ∈ X ↔ IsDescendant D p) (hY : ∀ q, q ∈ Y ↔ IsDescendant G q)
      (e : LayoutEquivalent E p q) : LayerSimulation E X Y := by
    intro x xx
    obtain ⟨n,S,ns,xx'⟩ := (hX x).mp xx
    have nw := (typed hD.1 ns).1
    obtain ⟨T,nt⟩ := total hG.1 nw
    obtain ⟨y,yt,xy⟩ := descendantRunSimulation H hw ha lad tw zz domain hD hG e n nw S T ns nt x xx'
    exact ⟨y,(hY y).mpr ⟨n,T,nt,yt⟩,xy⟩
  refine ⟨forward hD hG hX hY e,forward hG hD hY hX ?_⟩
  obtain ⟨i,x,y,px,qy,xy⟩ := e
  obtain ⟨j,r,ja,_,rp⟩ := (domain p).mp pr
  have e := (pairInj rp px).1
  subst j
  exact ⟨i,y,x,qy,px,(towerEquiv H tw lad ha ja).2.1 x y xy⟩

end IU4102.Native
