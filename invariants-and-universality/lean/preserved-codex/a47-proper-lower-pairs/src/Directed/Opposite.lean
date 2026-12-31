import Directed.Diffuse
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open LeastPredecessor.Internal

open _root_.Edge FirstJump.Minima.Internal

/-- Fix B and the transformed left name A. The variable input is the
label tape. The last test uses the right *digit* name. -/
def opposite (d : Design M) (B A U : Real M) (i j e : N M) (R : Real M) :=
  ∃ r, LeastPredecessor.Internal.Runs d.bits R r ∧
    ∃ y, LeastPredecessor.Internal.Runs d.main (join B (join r (perm r A i))) y ∧
      atom e B U (perm r y j)

theorem opposite_presented (b : TLe B X) (a : TLe W X) (u : TLe U X)
    (d : Design M) (i j e : N M) : Presented X (opposite d B W U i j e) := by
  let y := Scan.second X
  let x := Scan.first X
  have q : Presented X (atom e B U) :=
    ⟨_,raiseStages (join_le b u) (hit_stages e B U),fun _ => atom_iff.symm⟩
  unfold opposite
  apply Presented.extend _ (Scan.self X)
  apply Presented.extend _ ((Scan.fixed b).pair (y.pair (y.change (Scan.fixed a) i)))
  exact q.pre ((y.after x).change y j)

theorem weak_avoid (w : Weak X R) {E : Real M → Prop} (p : Presented X E)
    (q : AE (fun r => ¬E r)) : ¬ E R := by
  obtain ⟨D,d,v⟩ := p
  intro f
  exact w D d (fun k => (q k).sub fun _ h a => a ((v _).mp h)) ((v _).mpr f)

theorem Fair.glb (ad : AD M) {K : Real M → Real M} (h : Fair n K) (b : TLe B X) :
    AE (fun Z => Inverse.glb X (join B (K Z)) B) := by
  apply (h.1.both (h.pull (fresh_common ad X B))).mono
  rintro Z ⟨p,t⟩
  have z := ((degree_eq _ _).mp (join_congr B p)).1
  exact ⟨b,join_l _ _,fun _ a c => t _ a (c.trans z)⟩

def nextName (g : Arithmetic M) (B : Real M) (z : Fn M) (i j : N M) (R : Real M) :=
  name g.project (conditional g B z i j (expand g R))

theorem opposite_read (f : Programs g D₀)
    (a : Inside x₀) (l : Range g x₀) (p : Encoding g D₀ R (expand g R))
    (w : opposite D₀ B (name g.project x₀) U i j e R) :
    atom e B U (nextName g B x₀ i j R) := by
  obtain ⟨r,t,y,q,h⟩ := w
  have m := Program.readout_exact p.2.2.1
  have v := (Program.readout_exact t).symm.trans m
  subst r
  let z := turn g (expand g R) i x₀
  have d : Inside z := turn_inside p.1 a g i
  have c : Range g z := (left_transport p.1 g i).in_range a l
  rw [←turn_name p.1 a] at q
  have b := Program.readout_exact (f.mult B _ _ p.1 d p.2.1 c)
  have u : y = output g B (expand g R) z := (Program.readout_exact q).symm.trans b
  subst y
  rw [nextName,conditional,other,turn_name p.1 (translated_in g B p.1 d)]
  exact h

theorem label_ns (ad : AD M) (a : Inside x₀) (l : Range g x₀)
    (h : AE (fun Z => Encoding g D₀ Z (expand g Z))) (B : Real M) (i j : N M) :
    Fair D₀.unroll (nextName g B x₀ i j) ∧
    nonsingular (fun R => Program.readout (nextName g B x₀ i j R) D₀.unroll) := by
  have t := radix_conditional ad (L:=expand g) (expandD g) (expand_range g)
    (fun n => ⟨radix g n⟩) h a l B i j
  exact ⟨t,fun _ _ u => t.pull u⟩

end Product

end Directed
