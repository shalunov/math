import MartinLR.Passage.WidthBound
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

/-- A partial return with its stage and word. The dummy stage and word
on failure do not contribute to the estimates. -/
structure Return (M : Model.{u}) where
  done : N M → Real M → Prop
  time : Process M
  word : Process M
  runD : ChoiceDef M done
  timeD : Scalar time
  wordD : Scalar word
  after : ∀ n x, done n x → n ≤ time n x
  valid : ∀ n x, done n x → Level n (word n x)
  first : ∀ n x y, done n x → Agree x y (time n x) →
    done n y ∧ time n y = time n x ∧ word n y = word n x

variable {H : Reports M} {r y : Real M}

def finished (P : Return M) (t n : N M) (r : Real M) := P.done n r ∧ P.time n r ≤ t
def limitTime (P : Return M) (t n : N M) (r : Real M) :=
  if finished P t n r then P.time n r else t
def eligible (H : Reports M) (P : Return M) (n : N M) (r : Real M) (i : N M) :=
  i ≤ n ∧ H n i (P.word n r) (P.time n r) r
def exponent (H : Reports M) (P : Return M) (n : N M) (r : Real M) :=
  minim (eligible H P n r)
def rawCut (H : Reports M) (P : Return M) (n : N M) (r : Real M) :=
  pow (exponent H P n r)
def finalB (H : Reports M) (P : Return M) (n : N M) (r : Real M) :=
  if P.done n r then stretch (rawCut H P n r) (ev n) else 0
def earlyB (H : Reports M) (P : Return M) (k t n : N M) (r : Real M) :=
  if k ≤ n ∧ finished P t n r then finalB H P n r else 0

variable {P : Return M} {R : Γ → Real M}
theorem finishD (P : Return M) (t : Num A i) (n : Num A j) (r : RV A R) :
    D A (fun z => finished P (i z) (j z) (R z)) :=
  (P.runD n r).and ((P.timeD n r).le t)

theorem limitTimeD (P : Return M) (t : N M) : Scalar (limitTime P t) :=
  fun n r => Num.cond (finishD P (Num.const _) n r) (P.timeD n r) (Num.const _)

theorem same_return (u : finished P t n r) (g : Agree r y t) :
    finished P t n y ∧ P.time n y = P.time n r ∧ P.word n y = P.word n r := by
  obtain ⟨d,b,h⟩ := P.first n r y u.1 (g.mono u.2)
  exact ⟨⟨d,ll (.inl b) u.2⟩,b,h⟩

theorem Return.stop (P : Return M) (c : Coins m) (b : n ≤ t) (a : t ≤ c.width) :
    Stop c n (limitTime P t n) := by
  have v (r : Real M) : limitTime P t n r ≤ t := by
    unfold limitTime
    split
    · exact (by assumption : finished P t n r).2
    exact refl _
  constructor
  · exact Scalar.row (limitTimeD P t) _
  · intro x
    unfold limitTime
    split
    · exact P.after _ _ (by assumption : finished P t n x).1
    exact b
  · exact fun x => ll (v x) a
  intro i x y g e
  change limitTime P t n x = i at e
  subst i
  by_cases z : finished P t n x
  · rw [limitTime,ite_eq_left z] at g
    have h := same_return (t:=P.time n x) ⟨z.1,refl _⟩ g
    have q : finished P t n y := ⟨h.1.1,ll (.inl h.2.1) z.2⟩
    rw [limitTime,limitTime,ite_eq_left z,ite_eq_left q,h.2.1]
  rw [limitTime,ite_eq_right z] at g
  have u : ¬finished P t n y := fun h => z (same_return h (fun j l => (g j l).symm)).1
  rw [limitTime,limitTime,ite_eq_right z,ite_eq_right u]

theorem Tables.eligibleD (a : Tables H) (P : Return M) (n : Num A i) (r : RV A R) (u : Num A j) :
    D A (fun z => eligible H P (i z) (R z) (j z)) :=
  (u.le n).and (a.internal n u (P.wordD n r) (P.timeD n r) r)

theorem Tables.exponentD (a : Tables H) (P : Return M) : Scalar (exponent H P) := by
  intro Γ A i r b v
  exact minD (P:=fun z => eligible H P (i z) (r z))
    (a.eligibleD P b.up v.up (Num.norm (V.last A)))

theorem Tables.firstCut (a : Tables H) (v : P.done n r) :
    Machine.Smallest (eligible H P n r) (exponent H P n r) :=
  min_spec (fun i => a.eligibleD P (Num.const n) (RV.const r) i)
    ⟨n,refl _,a.full _ _ _ _ (P.valid _ _ v)⟩

theorem Tables.finalBD (a : Tables H) (P : Return M) : Scalar (finalB H P) :=
  fun n r => Num.cond (P.runD n r)
    (stretchD (powD (a.exponentD P n r)) (n.add n)) (Num.const _)

theorem Tables.earlyBD (a : Tables H) (P : Return M) (k : N M) : rowCodes (earlyB H P k) := by
  intro Γ A I J X i j x
  exact Num.cond (p:=fun z => k ≤ J z ∧ finished P (I z) (J z) (X z))
    (((Num.const _).le j).and (finishD P i j x)) (a.finalBD P j x) (Num.const _)

theorem earlyB_mono (H : Reports M) (P : Return M) (k s t : N M) (v : s ≤ t)
    (n : N M) (x : Real M) : earlyB H P k s n x ≤ earlyB H P k t n x := by
  unfold earlyB
  split
  · rename_i y
    rw [ite_eq_left (show k ≤ n ∧ finished P t n x from ⟨y.1,y.2.1,ll y.2.2 v⟩)]
    exact refl _
  exact zle _

theorem Tables.earlyBW (a : Tables H) (P : Return M) (k t n : N M) :
    Window t (earlyB H P k t n) := by
  intro x y h
  unfold earlyB
  by_cases e : k ≤ n ∧ finished P t n x
  · obtain ⟨u,v,r⟩ := same_return e.2 h
    have q : eligible H P n x = eligible H P n y := by
      funext i
      unfold eligible
      rw [v,r]
      exact propext (and_congr_right fun _ => ⟨a.known _ _ _ _ _ _ (h.mono e.2.2),
        a.known _ _ _ _ _ _ (fun j l => (h.mono e.2.2 j l).symm)⟩)
    rw [ite_eq_left e,ite_eq_left (And.intro e.1 u),finalB,finalB,
      ite_eq_left e.2.1,ite_eq_left u.1,rawCut,rawCut,exponent,exponent,q]
  rw [ite_eq_right e,ite_eq_right (fun v => e ⟨v.1,
    (same_return v.2 (fun j l => (h j l).symm)).1⟩)]

theorem Tables.finishes (a : Tables H) (P : Return M) (v : Observer X L e)
    (b : bounded (earlyB H P l) L r) : paid (finalB H P) L r := by
  let F := fun n x => if l ≤ n then finalB H P n x else 0
  have f : Scalar F := fun n r => Num.cond ((Num.const l).le n) (a.finalBD P n r) (Num.const _)
  have y : paid F L r := by
    apply b.pays v (a.earlyBD P l) f (earlyB_mono _ _ _)
    intro i
    refine ⟨P.time i r,?_⟩
    unfold F earlyB
    split
    · rename_i h
      by_cases g : P.done i r
      · rw [ite_eq_left (And.intro h (show finished P (P.time i r) i r from ⟨g,refl _⟩))]
        exact refl _
      rw [finalB,ite_eq_right g]
      exact zle _
    exact zle _
  exact y.eventually (a.finalBD P) f v fun i g => .inl (ite_eq_left g).symm

end MartinLR.Weighted
