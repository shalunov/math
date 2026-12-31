import MartinLR.Weighted.Series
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
variable {F L : Table M} {D : Real M}

/-- Approximation by increasing dyadics, from the empty allocation. Both
the stage and the horizon in the budget range over model naturals. -/
structure Semimeasure (X : Real M) (L : Table M) : Prop where
  comp : Effective X L
  empty : ∀ n, L n 0 = 0
  incr : ∀ n s, ev (L n s) ≤ L n (S s)
  bound : ∀ h s, sigma h (fun n => L n s) ≤ pow s

def increment (L : Table M) (n l : N M) :=
  IU823FO.cut (L n (S l)) (ev (L n l))

theorem Semimeasure.exact (u : Semimeasure X L) (n l : N M) :
    L n (S l) = plus (ev (L n l)) (increment L n l) := by
  obtain ⟨b,e⟩ := apart (u.incr n l)
  rw [increment,e,cut_plus]

theorem Semimeasure.compInc (u : Semimeasure X L) (r : Computes (bit X) a)
    (v : Computes (bit X) b) :
    Computes (bit X) (fun i => increment L (a i) (b i)) :=
  (u.comp.read r v.succ).cut ((u.comp.read r v).add (u.comp.read r v))

theorem Semimeasure.term (u : Semimeasure X L) (n s : N M) : L n s ≤ pow s := by
  have e : Inside (fun i => L i s) := (u.comp.read ident (kon _)).1
  have k := u.bound (S n) s
  rw [sigmaS e] at k
  exact ll (leQ _ _) k

theorem Semimeasure.units (u : Semimeasure X L) (n l : N M) :
    increment L n l ≤ pow (S l) := by
  have e := u.term n (S l)
  rw [u.exact] at e
  exact ll (leQ _ _) e

theorem rise_of_step (f : Effective X F) (r : ∀ n s, ev (F n s) ≤ F n (S s)) :
    Rising F := by
  intro n s t l
  obtain ⟨k,rfl⟩ := apart l
  apply D.ind (r:=fun k => stretch (F n s) (plus s k) ≤ stretch (F n (plus s k)) s) _ _ _ k
  · let v := (Num.const s).add (Num.norm (V.root M))
    exact (stretchD (Num.const _) v).le (stretchD (f.atD (Num.const _) v) (Num.const _))
  · rw [p0]
    exact refl _
  intro i h
  rw [ps,stretch_s]
  apply ll (sum_mono h h)
  rw [←stretch_add]
  exact stretch_mono _ (r _ _)

theorem Semimeasure.rise (u : Semimeasure X L) : Rising L := rise_of_step u.comp u.incr

/-- Word, length, depth and serial number are all part of the potential tag. -/
def tag (n w l j : N M) := cp (cp n w) (cp l j)
def TrueTag (L : Table M) (D : Real M) (i : N M) :=
  hi (lo i) = Cyl D (lo (lo i)) ∧ hi (hi i) < increment L (lo (lo i)) (lo (hi i))

theorem tag_iff (L : Table M) (D : Real M) (n w l j : N M) :
    TrueTag L D (tag n w l j) ↔ w = Cyl D n ∧ j < increment L n l := by
  simp only [TrueTag,tag,hi_cp,lo_cp]

theorem Semimeasure.check (u : Semimeasure X L) (v : TLe D X) :
    Check (bit X) (TrueTag L D) :=
  (Check.eq ident.left.right (Computes.tab (r:=fun _ => bit D) ident.left.left
    (Computes.ap v ident.right))).both
    (Check.lt ident.right.right (u.compInc ident.left.left ident.right.left))

/-- The exact numerator obtained by adding c(l) copies of 2^(-l-1). -/
def collect (c : Fn M) (s : N M) := iter 0 (fun l a => plus (ev a) (c l)) s

theorem collectStep (u : Inside c) : Step (fun l a => plus (ev a) (c l)) :=
  fun i z => (z.add z).add ((FnV.fixed u).call i)
theorem collect0 (u : Inside c) : collect c 0 = 0 := iter_zero _ (collectStep u)
theorem collectS (u : Inside c) (s : N M) :
    collect c (S s) = plus (ev (collect c s)) (c s) := iter_succ _ (collectStep u) _
theorem collectD {F : Γ → Fn M} (r : Num A i) (f : FnV A F) :
    Num A (fun z => collect (F z) (i z)) := by
  let k := Num.norm (V.last A.up)
  exact Num.iter (s:=fun z l v => plus (ev v) (F z l)) (Num.const _) r
    ((k.add k).add (Num.up f))

theorem collectPC {F : Table M} (r : Computes o a)
    (f : Computes o (fun i => F (lo i) (hi i))) :
    Computes o (fun i => collect (F i) (a i)) := by
  have h : Computes o (fun i => F (lo i) (lo (hi i))) :=
    (f.ap (ident.left.pair ident.right.left)).cong fun _ => by simp
  exact loop (s:=fun i l v => plus (ev v) (F i l)) r (kon _)
    ((ident.right.right.add ident.right.right).add h)

theorem collect_mono (u : Inside a) (v : Inside b) (l : ∀ i, i < n → a i ≤ b i) :
    collect a n ≤ collect b n := by
  apply D.ind (r:=fun k => k ≤ n → collect a k ≤ collect b k) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const n)).imp ((collectD i (FnV.fixed u)).le (collectD i (FnV.fixed v)))
  · intro _
    rw [collect0 u,collect0 v]
    exact refl _
  intro k h r
  rw [collectS u,collectS v]
  have e := h (le_of_lt (Sle.mp r))
  exact sum_mono (sum_mono e e) (l _ (Sle.mp r))

theorem Semimeasure.recombine (u : Semimeasure X L) (n s : N M) :
    collect (increment L n) s = L n s := by
  have d : Inside (increment L n) := (u.compInc (kon _) ident).1
  apply D.ind (r:=fun i => collect (increment L n) i = L n i) _ _ _ s
  · let v := Num.norm (V.root M)
    exact (collectD v (FnV.fixed d)).eq (u.comp.atD (Num.const _) v)
  · rw [collect0 d,u.empty]
  intro i h
  rw [collectS d,h,←u.exact]

end MartinLR.Weighted
