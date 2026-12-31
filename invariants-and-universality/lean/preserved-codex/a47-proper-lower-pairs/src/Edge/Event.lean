import Edge.Graph
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open Directed Directed.Design
variable {O : Real M} {d : Directed.Design M} {α : Fn M}
variable {φ ψ : Real M → Real M}

theorem avoids_bit (B : Real M) (i b : N M) : Presented B (fun V => bit V i ≠ b) := by
  let D (_ t : N M) (V : Real M) := i < t ∧ bit V i ≠ b
  have r : Stages B D := by
    constructor
    · exact fun _ _ _ _ h a => ⟨a.1,fun v => a.2 ((h i a.1).trans v)⟩
    · exact fun _ _ _ p _ a => ⟨tll a.1 p,a.2⟩
    exact (Check.lt (kon i) ident.right.left).both
      (Check.eq (samplePC ident.right.right (kon i)) (kon b)).neg
  exact ⟨D,r,fun _ => ⟨fun h => by obtain ⟨_,_,p⟩ := h 0;exact p,
    fun v _ => ⟨_,next _,v⟩⟩⟩

theorem ask_presented (n b : N M) (b₀ : TLe C B) (u : Scan B φ) (v : Scan B ψ) :
    Presented B (fun V => ask ⟨C,φ V,ψ V⟩ n ≠ b) := by
  have t := (Scan.fixed b₀).pair (u.pair v)
  have a := lo_le n
  apply ((avoids_bit B (lo n) b).pre t).of_eq
  exact fun V => by simp only [Directed.ask,a,ite_true,Seed.tuple]

/-- A single joint event on label, chart, and shared tape, with the
sampled real restricted by the supplier's closed atomless class. -/
def attempt (d : Directed.Design M) (O B P : Real M) (α : Fn M)
    (i j n b e k l m : N M) (R Z E : Real M) :=
  ∃ L, LeastPredecessor.Internal.Runs d.bits R L ∧
  ∃ S₀, LeastPredecessor.Internal.Runs d.bits Z S₀ ∧
  ∃ T, LeastPredecessor.Internal.Runs d.main (join B (join L S₀)) T ∧
  ∃ H, atom e P H R ∧
  ∃ U, LeastPredecessor.Internal.Runs l (join (join O (join B (perm L S₀ i))) E) U ∧
  ∃ V, LeastPredecessor.Internal.Runs m (join (join O (join B (perm L T j))) E) V ∧
    ask ⟨B,L,S₀⟩ n ≠ b ∧ clean e P α k H ∧ Difference (d.prime (cp n b)) H U V

def joint (d : Directed.Design M) (O B P : Real M) (α : Fn M)
    (i j n b e k l m : N M) (Y : Real M) :=
  attempt d O B P α i j n b e k l m (fstTape Y) (fstTape (sndTape Y)) (sndTape (sndTape Y))

theorem joint_join (d : Directed.Design M) (O B P : Real M) (α : Fn M) (i j n b e k l m : N M)
    (R Z E : Real M) :
    joint d O B P α i j n b e k l m (join R (join Z E)) ↔ attempt d O B P α i j n b e k l m R Z E := by
  simp only [joint,fst_join,snd_join]

theorem joint_presented (d : Directed.Design M) (p : TLe P O) (b₀ : TLe B O) (v : Computes (bit P) α)
    (i j n b e k l m : N M) : Presented O (joint d O B P α i j n b e k l m) := by
  let x := Scan.first O
  let y := Scan.second O
  let c := Scan.fixed b₀
  let o := Scan.fixed (TLe.refl O)
  let z := x.after x
  let t := z.after x
  let u := t.after x
  let w := u.after x
  unfold joint attempt atom
  apply Presented.extend _ x
  apply Presented.extend _ (x.after (y.after x))
  apply Presented.extend _ (c.pair ((y.after x).pair y))
  apply Presented.extend _ ((Scan.fixed p).pair u)
  apply Presented.extend _ ((o.pair (c.pair ((y.after t).change (y.after z) i))).pair (y.after (y.after u)))
  apply Presented.extend _ ((o.pair (c.pair ((y.after u).change (y.after z) j))).pair (y.after (y.after w)))
  exact (ask_presented n b b₀ (y.after w) (y.after u)).both
    (((clean_presented e k p v).pre (y.after z)).both
      (difference_presented _ (y.after x) y (y.after z)))

end Edge
