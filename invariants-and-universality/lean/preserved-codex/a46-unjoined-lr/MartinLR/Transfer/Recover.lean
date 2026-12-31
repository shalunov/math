import MartinLR.Transfer.Observe

/-! An actual fair-output comparison checks exactly the two alternatives
computed from the recovered random input. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

variable {R O Y Z B : Real M} {E : N M → Prop} {d : N M} {side : Prop}

def CheckAt (side : Prop) (h n d : N M) (E : N M → Prop) (B : Real M)
    (k : N M) (R Y Z : Real M) :=
  Witness side h n d E k (pack (n+k) B h) R Y Z

theorem earlier (e : LocalPred M E) (p : 2≤d) (l : i≤k)
    (u : CheckAt side h n d E B k R Y Z) :
    CheckAt side h n d E B i R Y Z := by
  obtain ⟨a,b,c,r,w⟩ := u
  refine ⟨restrict (signed_regular e p (upper e p _)) l a,
    restrict (signed_regular e p (lower e p _)) l b,c,r,?_⟩
  by_cases t : side
  · rw [ite_eq_left t] at w ⊢
    exact coarser l w
  rw [ite_eq_right t] at w ⊢
  exact coarser l w

theorem seen_mono (e : LocalPred M E) (p : 2≤d) (l : i≤k)
    (u : Seen side h n d E k (pack (n+k) B h)) : Seen side h n d E i (pack (n+i) B h) := by
  obtain ⟨R,Y,Z,w⟩ := u
  exact ⟨R,Y,Z,earlier e p l w⟩

theorem found_iff (e : LocalPred M E) (p : 2≤d) :
    Found side h n d E B ↔ ∀ k, Seen side h n d E k (pack (n+k) B h) := by
  constructor
  · rintro ⟨R,Y,Z,⟨a,b,u,v⟩,s⟩ k
    refine ⟨R,Y,Z,a k,b k,u,v,?_⟩
    by_cases t : side
    · rw [ite_eq_left t] at s ⊢;exact packed _ s
    rw [ite_eq_right t] at s ⊢;exact packed _ s
  intro q
  let T := CheckAt side h n d E B
  have a : ThreeD T := fun k r u v =>
    witnessD side h n d e k (packD ((Num.const _).add k) (RV.const _) (Num.const _)) r u v
  have l (k) : Local3 T k (cp h (n+k)) := by
    rintro R Y Z R' Y' Z' b c g ⟨u,v,s,t,w⟩
    have b' := radius h n k
    rw [local_pack c,local_pack g] at w
    rw [local_pack (c.mono b')] at s
    rw [local_pack (g.mono b')] at t
    exact ⟨keep b c u,keep b g v,s,t,w⟩
  obtain ⟨R,Y,Z,w⟩ := compact3 a l (fun _ _ l _ _ _ => earlier e p l) q
  refine ⟨R,Y,Z,⟨fun i => (w i).1,fun i => (w i).2.1,(w 0).2.2.1,
    (w 0).2.2.2.1⟩,recognize (n:=n) (fun i => ?_)⟩
  have v := (w i).2.2.2.2
  by_cases t : side <;> simp only [t,ite_true,ite_false] at v ⊢ <;> exact v

theorem fixed_input (e : LocalPred M E) (p : 2≤d) (a : RandomRows h O R)
    (u : Exact h n (up E (count n h) d) R Y)
    (v : Exact h n (down E (count n h) d) R Z)
    (w : Exact h n (density side E (count n h) d) R B) :
    Found side h n d E B ↔ E (pack n Y h) ∧ ¬E (pack n Z h) := by
  have r : Regular h n (up E (count n h) d) := signed_regular e p (upper e p _)
  have s : Regular h n (down E (count n h) d) := signed_regular e p (lower e p _)
  constructor
  · rintro ⟨T,X,W,⟨g,b,c,z⟩,j⟩
    have m : Same h B (if side then X else W) := fun i a => (j i a).symm
    have q : Same h R T := by
      by_cases t : side
      · simp only [density,ite_eq_left t] at m w
        exact inputs r a m w g
      simp only [density,ite_eq_right t] at m w
      exact inputs s a m w b
    rw [packed n (outputs r a q u g),packed n (outputs s a q v b)]
    exact ⟨c,z⟩
  rintro ⟨c,z⟩
  refine ⟨R,Y,Z,⟨u,v,c,z⟩,?_⟩
  by_cases t : side
  · simp only [density,ite_eq_left t] at w ⊢
    exact outputs r a (fun _ _ => rfl) u w
  simp only [density,ite_eq_right t] at w ⊢
  exact outputs s a (fun _ _ => rfl) v w

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
