import Directed.Boundary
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

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

def Determines (X : Real M) (n j u v : N M) :=
  stretch j u < times (rank X u) n ∧ times (S (rank X v)) n < stretch (S j) v

theorem determines_eq (t : 0 < n) (w : Determines X n i j k) : part X n = i := by
  have v := ceiling_interval (.inr w.2)
  apply anti (ltS.mp ((part_lt t (ltS.mpr (zle _))).mpr v))
  apply (total _ _).resolve_right
  intro y
  exact nlt (((part_lt t (llt (zle _) y)).mp y) j) w.1

theorem determines_exists (r : MartinLof P X) (v : 0 < n) :
    ∃ j k, Determines X n (part X n) j k := by
  obtain ⟨h,t⟩ := part_min X v
  obtain ⟨k,a⟩ := avoids_boundary r v h
  have e : ¬ceilingAt X n (part X n) := by
    intro w
    rcases casesN (part X n) with u|⟨i,u⟩
    · have q := strict_lower (random_nondyadic r) v w 0
      rw [u,zero_stretch] at q
      exact lt0 _ q
    rw [u] at w
    exact t i (by rw [u];exact next _) w
  apply Classical.byContradiction
  intro b
  exact e fun m => (total _ _).resolve_right fun z => b ⟨m,k,z,a⟩

theorem volumePC (g : Arithmetic M) (h : Computes o a) :
    Computes o (fun i => volume g (a i)) :=
  loop (s:=fun _ i y => times y (g.size i)) h (kon 1)
    (factorPC ident.right.right ((g.sizePC o).ap ident.right.left))

theorem numeralPC (g : Arithmetic M) (u : Computes o x₀) (h : Computes o a) :
    Computes o (fun i => numeral g x₀ (a i)) :=
  loop (s:=fun _ i y => plus (times y (g.size i)) (x₀ i)) h (kon 0)
    ((factorPC ident.right.right ((g.sizePC o).ap ident.right.left)).add (u.ap ident.right.left))

theorem determinesPC (h : Computes o (bit X)) (d : Computes o a) (u : Computes o b)
    (v : Computes o c) (p : Computes o f) :
    Check o (fun i => Determines X (a i) (b i) (c i) (f i)) :=
  (Check.lt (shiftPC u v) (factorPC (rankPC h v) d)).both
    (Check.lt (factorPC (rankPC h p).succ d) (shiftPC u.succ p))

theorem partsPC (g : Arithmetic M) (r : MartinLof P X) :
    Computes (bit X) (fun i => part X (volume g i)) := by
  let E := fun i z => Determines X (volume g i) (lo z) (lo (hi z)) (hi (hi z))
  have h : Check (bit X) (fun z => E (lo z) (hi z)) :=
    determinesPC (Computes.self (bitIn X)) (volumePC g ident.left) ident.right.left
      ident.right.right.left ident.right.right.right
  have v (i : N M) : ∃ z, E i z := by
    obtain ⟨j,k,p⟩ := determines_exists r (volume_pos g i)
    exact ⟨cp (part X (volume g i)) (cp j k),by simpa only [E,lo_cp,hi_cp] using p⟩
  obtain ⟨f,t,a⟩ := choose_check (P:=E) h v
  exact t.left.cong fun i => (determines_eq (volume_pos g i) (a i)).symm

theorem expansionPC (g : Arithmetic M) (r : MartinLof P X) : Computes (bit X) (expand g X) :=
  let t := partsPC g r
  (t.ap ident.succ).cut (factorPC t (g.sizePC _))

theorem forward_le (g : Arithmetic M) (r : MartinLof P X) :
    TLe (name g.project (expand g X)) X :=
  namePC g.projectPC (expansionPC g r)

end Product

end Directed
