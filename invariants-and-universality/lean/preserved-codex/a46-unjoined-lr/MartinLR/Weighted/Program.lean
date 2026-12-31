import MartinLR.Weighted.Flatten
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
variable {L F : Table M} {e l : N M}

/-- Internal bounded sums preserve total oracle computability. -/
theorem sigmaPC (r : Computes o a) (f : Computes o (fun i => F (lo i) (hi i))) :
    Computes o (fun i => sigma (a i) (F i)) := by
  have h : Computes o (fun i => F (lo i) (lo (hi i))) :=
    (f.ap (ident.left.pair ident.right.left)).cong fun _ => by simp
  exact loop (s:=fun i l v => plus v (F i l)) r (kon _) (ident.right.right.add h)

theorem sigma_grow (u : Inside a) (l : h ≤ t) : sigma h a ≤ sigma t a := by
  obtain ⟨b,rfl⟩ := apart l
  apply D.ind (r:=fun k => sigma h a ≤ sigma (plus h k) a) _ _ _ b
  · exact (Num.const _).le (sigmaD ((Num.const _).add (Num.norm (V.root M))) (FnV.fixed u))
  · rw [p0]
    exact refl _
  intro k ih
  rw [ps,sigmaS u]
  exact ll ih (leP _ _)

theorem summand (u : Inside a) (l : h < t) : a h ≤ sigma t a := by
  apply ll _ (sigma_grow u (Sle.mpr l))
  rw [sigmaS u]
  exact leQ _ _

def verified (X : Real M) (e i r : N M) :=
  IU8114.Finite.Verified X r ∧ IU8114.Finite.Row r e i 0
def raw (X : Real M) (e : N M) := approx (verified X e)
def affordable (X : Real M) (e t : N M) :=
  sigma t (fun n => raw X e n t) ≤ pow t

theorem verifies (X : Real M) (e : N M) : Verifier X (verified X e) :=
  (IU8114.Finite.verifiedPC X ident.right).both
    (IU8114.Finite.rowPC ident.right (kon _) ident.left (kon _))

theorem rawPC (v : Computes (bit X) a) (n : Computes (bit X) b)
    (t : Computes (bit X) c) :
    Computes (bit X) (fun i => raw X (a i) (b i) (c i)) := by
  apply collectPC (F:=fun i => units (seen (verified X (a i)) (c i)) (b i)) t
  apply tallyPC (T:=fun i j => seen (verified X (a (lo i))) (c (lo i))
    (cp (b (lo i)) (cp (hi i) j))) _ (stretchPC (kon 1) ident.right.succ)
  apply checkSome (T:=fun i r => verified X (a (lo (lo i)))
    (cp (b (lo (lo i))) (cp (hi (lo i)) (hi i))) r) _ (t.ap ident.left.left)
  let g := ident (o:=bit X) |>.left.left.left
  exact (IU8114.Finite.verifiedPC X ident.right).both
    (IU8114.Finite.rowPC ident.right (v.ap g)
      ((n.ap g).pair (ident.left.left.right.pair ident.left.right)) (kon _))

theorem affordablePC (v : Computes (bit X) a) (t : Computes (bit X) b) :
    Check (bit X) (fun i => affordable X (a i) (b i)) :=
  Check.le (sigmaPC (F:=fun i n => raw X (a i) n (b i)) t
    (rawPC (v.ap ident.left) ident.right (t.ap ident.left))) (stretchPC (kon _) t)

/-- The failed affordability test freezes that step's previous allocation.
Each subsequently accepted stage must pass a new whole-prefix check. -/
def bank (X : Real M) (e n t : N M) := iter 0
  (fun k z => if affordable X e (S k) then
    (if n < S k then raw X e n (S k) else 0) else ev z) t

theorem bankPC (v : Computes (bit X) a) (n : Computes (bit X) b)
    (t : Computes (bit X) c) :
    Computes (bit X) (fun i => bank X (a i) (b i) (c i)) := by
  let k := ident (o:=bit X) |>.right.left.succ
  let z := ident (o:=bit X) |>.right.right
  exact loop (s:=fun i j y => if affordable X (a i) (S j) then
    (if b i < S j then raw X (a i) (b i) (S j) else 0) else ev y)
    t (kon _) ((affordablePC (v.ap ident.left) k).choose
      ((n.ap ident.left).iflt k (rawPC (v.ap ident.left) (n.ap ident.left) k) (kon _)) (z.add z))

theorem bankStep (X : Real M) (e n : N M) :
    Step (M:=M) (fun k z => if affordable X e (S k) then
      (if n < S k then raw X e n (S k) else 0) else ev z) :=
  fun i z => Num.cond ((affordablePC (X:=X) (kon e) ident.succ).localPred i)
    (Num.cond ((Num.const n).lt i.s)
      ((FnV.fixed (rawPC (X:=X) (kon e) (kon n) ident.succ).1).call i)
      (Num.const _)) (z.add z)
theorem bank_zero (X : Real M) (e n : N M) : bank X e n 0 = 0 :=
  iter_zero _ (bankStep X e n)
theorem bank_s (X : Real M) (e n t : N M) :
    bank X e n (S t) = if affordable X e (S t) then
      (if n < S t then raw X e n (S t) else 0) else ev (bank X e n t) :=
  iter_succ _ (bankStep X e n) _

theorem raw_step (X : Real M) (e n s : N M) : ev (raw X e n s) ≤ raw X e n (S s) := by
  have h := (verifies X e).increasing n s (S s) (.inr (next _))
  rw [stretch_s,←stretch_add] at h
  exact cancel_stretch h

theorem bank_raw (X : Real M) (e n t : N M) : bank X e n t ≤ raw X e n t := by
  apply D.ind (r:=fun k => bank X e n k ≤ raw X e n k) _ _ _ t
  · let i := Num.norm (V.root M)
    exact ((FnV.fixed (bankPC (X:=X) (kon _) (kon _) ident).1).call i).le
      ((FnV.fixed (rawPC (X:=X) (kon _) (kon _) ident).1).call i)
  · rw [bank_zero]; exact zle _
  intro k h
  rw [bank_s]
  split
  · split
    · exact refl _
    exact zle _
  exact ll (sum_mono h h) (raw_step X e n k)

theorem bank_late (X : Real M) (e : N M) (l : t ≤ n) : bank X e n t = 0 := by
  apply D.ind (r:=fun k => k ≤ n → bank X e n k = 0) _ _ _ t l
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp
      (((FnV.fixed (bankPC (X:=X) (kon _) (kon _) ident).1).call i).eq (Num.const _))
  · intro _; exact bank_zero _ _ _
  intro k h u
  rw [bank_s,h (le_of_lt (Sle.mp u)),ite_eq_right (nlt u),ev,p0]
  split <;> rfl

theorem bank_step (X : Real M) (e n s : N M) : ev (bank X e n s) ≤ bank X e n (S s) := by
  rw [bank_s]
  split
  · split
    · have h := bank_raw X e n s
      exact ll (sum_mono h h) (raw_step X e n s)
    rename_i h
    rw [bank_late _ _ (le_of_lt (Sle.mp ((total _ _).resolve_right h))),ev,p0]
    exact refl _
  exact refl _

theorem bank_bound (X : Real M) (e h s : N M) :
    sigma h (fun n => bank X e n s) ≤ pow s := by
  have c (t : N M) : Inside (fun n => bank X e n t) := (bankPC (kon _) ident (kon _)).1
  apply D.ind (r:=fun t => sigma h (fun n => bank X e n t) ≤ pow t) _ _ _ s
  · let i := Num.norm (V.root M)
    exact ((FnV.fixed (sigmaPC (F:=fun t n => bank X e n t)
      (kon h) (bankPC (kon _) ident.right ident.left)).1).call i).le (powD i)
  · simp only [bank_zero]
    rw [show sigma h (fun _ => 0) = 0 from times_zero _]
    exact zle _
  intro j ih
  by_cases u : affordable X e (S j)
  · rcases total h (S j) with l|l
    · apply ll (sigma_grow (c _) l)
      exact ll (sigma_mono (c _) (rawPC (X:=X) (kon e) ident (kon _)).1
        fun _ _ => bank_raw X _ _ _) u
    let a := fun n => bank X e n (S j)
    have q : sigma h a = sigma (S j) a := by
      obtain ⟨m,rfl⟩ := apart (le_of_lt l)
      apply D.ind (r:=fun i => sigma (plus (S j) i) a = sigma (S j) a) _ _ _ m
      · let k := Num.norm (V.root M)
        exact (sigmaD ((Num.const _).add k) (FnV.fixed (c _))).eq (Num.const _)
      · rw [p0]
      intro i r
      rw [ps,sigmaS (c _),bank_late _ _ (leP _ _),p0,r]
    rw [q]
    exact ll (sigma_mono (c _) (rawPC (X:=X) (kon e) ident (kon _)).1
      fun _ _ => bank_raw X _ _ _) u
  simp only [bank_s,u,ite_false,ev]
  rw [sigma_add (c _) (c _),pow,stretch_s]
  exact sum_mono ih ih

theorem bank_semi (X : Real M) (e : N M) : Semimeasure X (bank X e) :=
  ⟨bankPC (kon _) ident.left ident.right,bank_zero X e,bank_step X e,bank_bound X e⟩

end MartinLR.Weighted
