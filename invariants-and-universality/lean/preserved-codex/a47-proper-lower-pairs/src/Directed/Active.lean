import Directed.Lists
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

/-- Main-row cyclic projections are stored in the untouched bank,
using the fixed plus interpretation even when the row is inactive. -/
def sampleBit (X : Real M) (r k : N M) := bit X (cp (cp r k) 0)
def cyclic (X : Real M) (r : N M) := tape (sampleBit X r)

theorem cyclicPC (u : TLe X Y) (r : N M) : Computes (bit Y) (sampleBit X r) :=
  Computes.ap (a:=bit X) (b:=fun k => cp (cp r k) 0) u (((kon r).pair ident).pair (kon 0))

theorem cyclic_bit (X : Real M) (r k : N M) : bit (cyclic X r) k = sampleBit X r k := by
  rw [cyclic,(cyclicPC (TLe.refl X) r).1.bit_tape,sampleBit,bit_bool]

theorem cyclic_le (u : TLe X Y) (r : N M) : TLe (cyclic X r) Y :=
  (cyclicPC u r).cong fun k => (cyclic_bit X r k).symm

theorem cyclic_perm (R X : Real M) (i r : N M) : cyclic (perm R X i) r = cyclic X r := by
  apply Real.by_bit
  intro k
  rw [cyclic_bit,cyclic_bit,sampleBit,sampleBit,perm,toggle_bit,mask_bit,mark]
  have v (y : N M) : IU823FO.bx (bit X y) 0 = bit X y := by
    by_cases e : bit X y = 0
    · simp [IU823FO.bx,e]
    simpa [IU823FO.bx,IU823FO.bool,e] using bit_bool X y
  simp only [hi_cp,ite_true,ite_self,v]

theorem modular_difference {a b z c q : N M} (l : a < q)
    (p : plus a z = b ∨ plus a z = plus b q) (t : plus z c = 0 ∨ plus z c = q) :
    plus b c = a ∨ plus b c = plus a q := by
  have aux : plus (plus a z) c = plus a (plus z c) := add_assoc _ _ _
  rcases p with p|p
  · rw [p] at aux
    exact t.imp (fun y => by rw [aux,y,p0]) (fun y => by rw [aux,y])
  rw [p,add_assoc,comm q c,←add_assoc b c,comm (plus b c) q] at aux
  rcases t with t|t
  · rw [t,p0] at aux
    exact False.elim (nlt (aux ▸ (leP q (plus b c))) l)
  rw [t,comm a q] at aux
  exact .inl (cancel aux)

/-- These are digit identities, before passing to a shared coin test.
T is the product of the label and chart in the plus group and h is
the negative cyclic projection of the label. -/
def PlusRow (q : N M) (A B Z h : Real M) :=
  ∀ n, ∃ a b z c, a < q ∧ b < q ∧ z < q ∧ c < q ∧
    At A n a ∧ At B n b ∧ At Z n z ∧ At h n c ∧
    (plus a z = b ∨ plus a z = plus b q) ∧ (plus z c = 0 ∨ plus z c = q)

theorem PlusRow.difference (u : PlusRow k X W Z R) : Difference k R X W := by
  intro n
  obtain ⟨a,b,z,c,l,m,_,t,u,v,_,w,p,q⟩ := u n
  exact ⟨a,b,c,l,m,t,u,v,w,modular_difference l p q⟩

theorem fixed_success {L : Real M → Real M → Prop}
    (a : TLe X U) (b : TLe W V) (r : L X W) : Shared L U V := by
  intro h
  obtain ⟨t,p⟩ := h.exists_mem
  exact p ⟨X,W,a.trans (join_l _ _),b.trans (join_l _ _),r⟩

namespace Design
variable {d : Design M} {s₀ : Seed M}

def Active (d : Design M) (s : Seed M) :=
  ∀ n, let r := cp n (ask s n)
       let e := d.sampler r
       let h := Program.readout (d.root s) e
       Finite.Implements (d.root s) e (bit h) ∧
       PlusRow (d.prime r) (cyclic s.chart r) (cyclic (d.right s) r) (cyclic s.label r) h

theorem active_test (h : MartinLof P (d.root s₀)) (a : d.Active s₀) (i j n : N M) :
    Seen d P (join P (d.root s₀)) (leftAt s₀ i) (d.rightAt s₀ j) n (ask s₀ n) := by
  let r := cp n (ask s₀ n)
  obtain ⟨u,p⟩ := a n
  refine ⟨_,(implement_le u).trans (join_r _ _),⟨_,h,u⟩,?_⟩
  have l := cyclic_le (join_r s₀.base (perm s₀.label s₀.chart i)) r
  have t := cyclic_le (join_r s₀.base (perm s₀.label (d.right s₀) j)) r
  rw [cyclic_perm] at l t
  exact fixed_success l t p.difference

end Design
end Directed
