import MartinLR.Grid.Observations
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Observations
open Computes RR.Internal.Cubical
variable {X Y D : Real M} (O : Observations X) (T : Tree M)

def address (i : N M) (Y : Real M) := cp i (Cyl Y (O.width i))
def Match (Y : Real M) (i s a : N M) (U : Row M) :=
  O.n i = U.n ∧ O.stop i = s ∧ O.a i = a ∧
    ∀ j, j ≤ a → j ≤ U.n → ∀ l, U.n ≤ l → l ≤ s → ∀ w, Level U.n w →
      (O.accepts (O.address i Y) j l w ↔ U.H j l w)

theorem words_eq {U : Row M} (h : O.Match Y i m a U)
    (v : ∀ j l w, U.H j l w → Level U.n w) :
    O.words (O.address i Y) = Rows (U.Union m) (S a) := by
  obtain ⟨b,c,e,g⟩ := h
  have z : lo (O.address i Y) = i := lo_cp _ _
  funext w
  apply propext
  unfold words seen
  rw [z,b,c,e]
  constructor
  · rintro ⟨u,j,t,p,l,s',r,v'⟩
    exact ⟨j,t,p,l,r,ltS.mp s',(g _ (ltS.mp t) p _ r (ltS.mp s') _ u).mp v'⟩
  rintro ⟨j,t,p,l,r,s',v'⟩
  have u := v _ _ _ v'
  exact ⟨u,j,t,p,l,ltS.mpr s',r,(g _ (ltS.mp t) p _ r s' _ u).mpr v'⟩

theorem full_list {U : Row M} (h : O.Match Y i m a U)
    (v : ∀ j l w, U.H j l w → Level U.n w) :
    let B := Rows (U.Union m) (S a)
    let l := O.list (O.address i Y)
    count B = lo l ∧ Lists B (count B) (look l) := by
  have s := O.lists (O.address i Y)
  rw [O.words_eq h v] at s
  let l := O.list (O.address i Y)
  have c : Card (Rows (U.Union m) (S a)) (lo l) := by
    refine ⟨graphOf (look l),?_⟩
    rw [(Lottery.look_in l).graph.fun_eq]
    exact s
  exact ⟨c.value,by rw [c.value];exact s⟩

theorem hit_eq {U : Row M} (h : O.Match Y i m a U)
    (v : ∀ j l w, U.H j l w → Level U.n w) (D : Real M) :
    O.clopen.hit i (Cyl D (O.n i)) Y ↔
      U.Kept m a (look (O.list (O.address i Y))) (Cyl D U.n) := by
  have c := (O.full_list h v).1
  have t : pow (S (3*O.a i)) = 2*pow a*pow a*pow a := by
    rw [h.2.2.1,twoS,show 3*a = a+a+a by grind,powPlus,powPlus];grind
  change Clip (look (O.list (O.address i Y))) (lo (O.list (O.address i Y)))
      (pow (S (3*O.a i))) (Cyl D (O.n i)) ↔ _
  rw [t,h.1,Row.Kept,c]

/-- The sentinel outside the completed range cannot equal any
    word of the requested length. It requires no true stream. -/
def listing (F : Fn M) (Y : Real M) (i : N M) :=
  if i < T.last then look (O.list (O.address (F i) Y)) else fun _ => cp (S (T.row i).n) 0
def materialize (F : Fn M) (Y : Real M) := {T with listing := O.listing T F Y}

def hit (F : Fn M) (D Y : Real M) (i : N M) :=
  O.clopen.hit (F i) (Cyl D (O.n (F i))) Y

def Reads (F : Fn M) (D Y : Real M) :=
  ∀ i, i < T.last → (T.row i).Valid D T.q ∧
    O.Match Y (F i) (T.stopAt i) (limitExp T.p T.r) (T.row i)

theorem kept_eq (h : O.Reads T f D Y) (i : N M) :
    (O.materialize T f Y).kept D i ↔ i < T.last ∧ O.hit f D Y i := by
  by_cases t : i < T.last
  · obtain ⟨a,b⟩ := h _ t
    rw [and_iff_right t,hit,O.hit_eq b a.2.2.2.1 D]
    change (T.row i).Kept _ _ (O.listing T f Y i) _ ↔ _
    rw [listing,ite_eq_left t]
    rfl
  refine iff_of_false ?_ (fun a => t a.1)
  rintro ⟨j,_,_,e⟩
  change O.listing T f Y i j = Cyl D (T.row i).n at e
  rw [listing,ite_eq_right t] at e
  have p := congrArg lo e
  simp only [lo_cp,Cyl,lo_tab] at p
  exact ne_of_lt (next _) p.symm

theorem hitD (b : Inside f) (D Y : Real M) : LocalPred M (O.hit f D Y) := by
  intro Γ A I i
  let j := (FnV.fixed b).call i
  let w := (FnV.fixed O.nPC.1).call j
  let d := (FnV.fixed O.wPC.1).call j
  let t := (FnV.fixed O.listPC.1).call (j.cp (cylD (RV.const Y) d))
  let a := (FnV.fixed O.clopen.hPC.1).call j
  let x := Num.norm (V.last A)
  apply IU823FO.D.exN
  exact (x.lt t.lo.up).and ((x.lt (powD a).up).and ((t.up.look x).eq (cylD (RV.const D) w).up))
end Schedule.Observations

end MartinLR.Grid
