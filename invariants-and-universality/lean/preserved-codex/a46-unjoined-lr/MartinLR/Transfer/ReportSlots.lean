import MartinLR.Transfer.ReportRead

/-! The oracles used to choose slots do not include the representative
or any guesses. Each report starts with the horizon of its finite menu. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}


structure Slots (x d : Real M) (E : Real M → Prop) (e : N M) where
  len : Fn M
  pos : Fn M
  read : Fn M
  clock : Fn M
  lenPC : Computes (bit d) len
  posPC : Computes (bit d) pos
  readPC : Computes (bit d) read
  clockPC : Computes (bit (jump x)) clock
  lenInc : SignStream.Increasing len
  posInc : SignStream.Increasing pos
  before : ∀ i, len i < pos i
  reports : ∀ r, E r → ∀ a, Implements (join d r) e a → ∀ i,
    a i < len i ∧ ∀ s, len i ≤ s → read (cp i (Cyl r s)) = a i
  null : ∀ j, Thin (Settling.late x clock) j
  guesses : ∀ r, ¬Settling.late x clock r → ∀ m F Y,
    Minimum (join x r) m → TLe x F → MartinLof (join F r) m → TLe Y (join F r) →
    ∃ p b, ∀ i, b≤i → Agree (Settling.guess F p (clock (len i))
      (Cyl r (pos i))) Y (len i)

theorem slots (ad : AD M) {d : Real M} (h : TLe (jump x) d)
    (u : PathClass d E) (q : Total d E e) : Nonempty (Slots x d E e) := by
  obtain ⟨a,g,v,l,w,b⟩ := bounded u q
  obtain ⟨c,t,hc,j,y⟩ := Settling.guesses ad x
  obtain ⟨k,s,inc,p⟩ := faster ((Computes.trans h t).ap v)
  refine ⟨a,k,g,c,v,s,w,t,l,inc,fun i => llt (hc _) (p i),b,j,?_⟩
  intro r m t F Y e f d g
  obtain ⟨p',b',h'⟩ := y r m t F Y e f d g
  exact ⟨p',b',fun i h => h' _ (ll h (SignStream.large v.1 l i)) _ (le_of_lt (p i))⟩

variable {d F D : Real M} {p : N M}
def menu (w j : N M) (D : Real M) := look (hi w) (cp j (Cyl D (lo w)))
def Defect (o : BitOrder M) (a : Fn M) (D y : Real M) (i : N M) :=
  ∃ j, Codes.Miss o i j (menu (a i) j D) y

namespace Slots
variable (L : Slots x d E e)

def estimate (F : Real M) (v : N M) :=
  let p := lo v
  let i := lo (hi v)
  let j := lo (hi (hi v))
  let w := hi (hi (hi v))
  menu (L.read (cp i w)) j (Settling.guess F p (L.clock (L.len i)) w)

theorem internal (F : Real M) : Inside (L.estimate F) := by
  let v := Num.norm (V.root M)
  let i := v.hi.lo
  let w := v.hi.hi.hi
  let a := (FnV.fixed L.readPC.1).call (i.cp w)
  let b := (FnV.fixed L.clockPC.1).call ((FnV.fixed L.lenPC.1).call i)
  exact graph_exists (a.hi.look (v.hi.hi.lo.cp (cylD (Settling.guessD F v.lo b w) a.lo)))

theorem agrees (h : E r) (q : Implements (join d r) e a)
    (u : Agree (Settling.guess F p (L.clock (L.len i)) (Cyl r (L.pos i))) D (L.len i))
    (j : N M) :
    Codes.report L.pos (L.estimate F) p i j r = menu (a i) j D := by
  obtain ⟨b,c⟩ := L.reports _ h _ q i
  unfold Codes.report estimate
  simp only [lo_cp,hi_cp,c _ (le_of_lt (L.before i)),menu,
    cyl_eq (u.mono (ll (lo_le (a i)) (le_of_lt b)))]

theorem finite {o : BitOrder M} (h : E r) (q : Implements (join d r) e a)
    (s : ¬Settling.late x L.clock r) (v : Minimum (join x r) m)
    (high : TLe x F) (p : MartinLof (join F r) m) (w : TLe D (join F r))
    (j : Codes.Eventually o L.pos (L.estimate F) r y) :
    ∃ n, ∀ i, n<i → ¬Defect o a D y i := by
  obtain ⟨p,b,g⟩ := L.guesses r s m F D v high p w
  obtain ⟨t,c⟩ := j p
  refine ⟨plus t b, fun i l => ?_⟩
  rintro ⟨d,h'⟩
  apply c _ (llt (leP _ _) l) d
  rwa [L.agrees h q (g i (ll (leQ _ _) (le_of_lt l)))]

end Slots
end Reports
end MartinLR.Transfer
