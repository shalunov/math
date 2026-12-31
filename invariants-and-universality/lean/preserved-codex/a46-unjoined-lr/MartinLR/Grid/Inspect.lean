import MartinLR.Grid.Requests
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 285000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Reader
open Computes
variable {X Y w A' : Real M} {s p e r : N M} {E : Entries M}

def timely (U : Real M) (e : N M) (a : Fn M) (v : N M) :=
  present v ∧ ¬Cross U e (depth v) (right v) (a (len v))

def mark (U : Real M) (e : N M) (a : Fn M) (v : N M) :=
  if timely U e a v then cp 1 (cp (parent v) (word v)) else 0

/-- No negative search is used. For a proposed leaf, inspect the
    finite crossing computation through exactly its prescribed time. -/
def inspect (w X : Real M) (e : N M) (f a : Fn M) (z : N M) :=
  mark (join w X) e a (read f X (pred (lo z)) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z))))

theorem inspect_at (w X : Real M) (e : N M) (f a : Fn M) (k s p j : N M) :
    Clock.get (inspect w X e f a) (S k) s p j =
      mark (join w X) e a (read f X k s p j) := by
  simp only [Clock.get,inspect,lo_cp,hi_cp,pred_s]

theorem crossAbove {U : Real M} {a b c : Fn M} (v : TLe U A')
    (e : N M) (d : Computes (IU823FO.bit A') a)
    (p : Computes (IU823FO.bit A') b) (t : Computes (IU823FO.bit A') c) :
    Check (IU823FO.bit A') (fun z => Cross U e (a z) (b z) (c z)) := by
  have l : Computes (IU823FO.bit A') (IU823FO.bit U) := v
  have r := crossPC U (kon e) ident.left ident.right.left ident.right.right
  unfold Check at *
  exact ((l.trans r).ap (d.pair (p.pair t))).cong (by intro i;simp only [lo_cp,hi_cp])

theorem inspectPC (u : Positive w f) (l : TLe (join w X) A')
    (e : N M) (a : Computes (IU823FO.bit A') g) :
    Computes (IU823FO.bit A') (inspect w X e f g) := by
  have r : Computes (IU823FO.bit A') (IU823FO.bit (join w X)) := l
  have w' : Computes (IU823FO.bit A') (IU823FO.bit w) := r.trans (join_l _ _)
  have x : Computes (IU823FO.bit A') (IU823FO.bit X) := r.trans (join_r _ _)
  have t := Computes.tab (r:=fun _ => IU823FO.bit X) ident.right.left (x.ap ident.right)
  have v := (w'.trans u.comp).ap (t.pair (ident.left.prev.pair ident.right))
  have b := crossAbove l e v.right.right.left.left v.right.right.right.right
    (a.ap v.right.right.right.left)
  refine (((Check.eq v.left (kon 1)).both b.neg).choose
    ((kon 1).pair (v.right.left.pair v.right.right.left)) (kon 0)).cong (fun i => ?_)
  simp only [inspect,read,index,Cyl,mark,timely,present,depth,word,right,len,parent,full_pair]
  split <;> rfl

theorem tagged_mark {U : Real M} {e v : N M} {a : Fn M} :
    Clock.tagged (mark U e a v) ↔ timely U e a v := by
  unfold mark Clock.tagged
  split
  next h => exact iff_of_true (lo_cp _ _) h
  next h =>
    refine iff_of_false (fun t => ?_) h
    have q := lo_le (0:N M)
    rw [t] at q
    exact nlt q one_pos

theorem history (w : Real M) (u : Coherent E f X) (a : RootExponent (S k) r)
    (e : N M) (t : Fn M) : Clock.History E (inspect w X e f t) k r := by
  constructor
  · intro s p j b
    rw [inspect_at,tagged_mark] at b
    obtain ⟨q,m,d,h,Y,z,_⟩ := u.geometry _ _ _ _ b.1
    rw [inspect_at,mark,ite_eq_left b]
    simp only [Clock.depth,Clock.word,Clock.root,lo_cp,hi_cp]
    exact ⟨q,m,d,h _ a,Y,z⟩
  intro s p j b y l i v
  rw [inspect_at,tagged_mark] at b
  rw [inspect_at,inspect_at,u.progress _ _ _ _ b.1 _ l _ v]

theorem trace {T : Tree M} (v : Appears T X k f) (w : Real M)
    (t : ∀ i, i ≤ T.last → g (T.lengths i) = (T.row i).inspect) :
    Clock.Trace T (join w X) e k (inspect w X e f g) := by
  obtain ⟨p,s,b,h⟩ := v.replay
  refine ⟨v.size,v.wordDepth,fun j l => ⟨s,p,fun i q => ?_⟩⟩
  have z := ll q l
  obtain ⟨u,c,y,n,r⟩ := h _ z
  have iff : timely (join w X) e g (read f X k s p i) ↔ T.timely (join w X) e i := by
    rw [timely,and_iff_right u,depth,y,v.wordDepth _ z,r,n,t _ z]
    rfl
  rw [inspect_at]
  refine ⟨tagged_mark.trans iff,fun a => ?_⟩
  rw [mark,ite_eq_left (iff.mpr a)]
  simp only [Clock.root,Clock.word,lo_cp,hi_cp,c,y]
  exact ⟨trivial,trivial⟩
end Schedule.Reader

end MartinLR.Grid
