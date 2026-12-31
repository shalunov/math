import Inverse.GenericBoard
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : N M → Real M} {h : Fn M}

def Table (D₀ : N M → Real M) (h : Fn M) :=
  ∀ i n, ExactMask (lo (h (cp i n))) n (stage (D₀ i) 0 n) ∧
    hi (h (cp i n)) = charge (D₀ i) 0 n

def cheapRows (D₀ : N M → Real M) :=
  ∀ i k, ∃ n, Cap (D₀ (cp i n)) k 1

def passesRows (D₀ : N M → Real M) (X : Real M) :=
  ∀ i, ∃ n, ¬ OpenAt (D₀ (cp i n)) 0 X

theorem chargesPC (u : Computes (bit X) h) (d : Table D₀ h) :
    Computes (bit X) (fun i => charge (D₀ (lo i)) 0 (hi i)) :=
  (u.ap (ident.left.pair ident.right)).right.cong (fun _ => (d _ _).2)

theorem tableCap (u : Computes (bit X) h) (d : Table D₀ h) :
    Check (bit (jump X)) (fun i => Cap (D₀ (lo i)) (hi i) 1) := by
  let L := fun i n => ¬ stretch (charge (D₀ (lo i)) 0 n) (hi i) ≤ stretch 1 n
  have t : Check (bit X) (fun i => L (lo i) (hi i)) := by
    have c := (chargesPC u d).ap (ident.left.left.pair ident.right)
    apply (Check.le (shiftPC c ident.left.right) (shiftPC (kon 1) ident.right)).neg.congr
    intro i
    simp only [L,lo_cp,hi_cp]
  apply (jump_query (P:=L) t).neg.congr
  intro i
  simp only [L,Cap,not_exists,not_not]

theorem tableReaches (u : Computes (bit X) h) (d : Table D₀ h) :
    Check (bit (jump X)) (fun i => ∃ n, Reaches (D₀ (lo i)) 0 (lo (hi i)) (hi (hi i)) n) := by
  apply jump_query (P:=fun i n => Reaches (D₀ (lo i)) 0 (lo (hi i)) (hi (hi i)) n)
  have c := (chargesPC u d).ap (ident.left.left.pair ident.right)
  apply (Check.le (shiftPC ident.left.right.right ident.right)
    (shiftPC c ident.left.right.left)).congr
  intro i
  simp only [Reaches,lo_cp,hi_cp]

theorem tableGrid (u : Computes (bit X) h) (d : Table D₀ h) :
    Check (bit (jump X)) (fun i => Grid (D₀ (lo i)) (lo (hi i)) (hi (hi i))) := by
  have t := tableReaches u d
  exact t.both ((t.pre (ident.left.pair (ident.right.left.pair ident.right.right.succ))).neg.congr
    fun _ => by simp only [lo_cp,hi_cp])

theorem selectCells (u : Computes (bit X) h) (d : Table D₀ h) (z : cheapRows D₀) :
    ∃ f, Computes (bit (jump X)) f ∧
      ∀ i, Cap (D₀ (cp i (f i))) (rate (S 1) (cp i 0)) 1 := by
  apply choose_check (P:=fun i n => Cap (D₀ (cp i n)) (rate (S 1) (cp i 0)) 1)
  · have l := (ident (o:=bit (jump X))).left.pair (kon 0)
    apply ((tableCap u d).pre ((ident.left.pair ident.right).pair
      (((kon (S 1)).add l.succ).add l.succ))).congr
    intro i
    simp only [lo_cp,hi_cp,rate]
  exact fun i => z i _

theorem selectDigits (u : Computes (bit X) h) (d : Table D₀ h) :
    ∃ f, Computes (bit (jump X)) f ∧ ∀ i k, Digit (D₀ i) k (f (cp i k)) := by
  obtain ⟨f,g,t⟩ := choose_check (P:=fun i j => Grid (D₀ (lo i)) (hi i) j)
    (((tableGrid u d).pre (ident.left.left.pair (ident.left.right.pair ident.right))).congr
      fun _ => by simp only [lo_cp,hi_cp]) (fun _ => ⟨_,grid_lower _ _⟩)
  refine ⟨f,g,fun i k => ?_⟩
  have l := t (cp i k)
  simp only [lo_cp,hi_cp] at l
  exact ⟨l.1,fun n => (total _ _).resolve_right fun p => l.2 ⟨n,le_of_lt p⟩⟩

end Inverse
