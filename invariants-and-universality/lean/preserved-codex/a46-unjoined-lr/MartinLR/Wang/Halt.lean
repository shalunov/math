import MartinLR.Wang.Approx
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

/-- The positive address of row i is S i. The printed exponent
h + address + e + 2 uses zero-based test levels. -/
def width (h i e : N M) := plus (plus (S h) (S i)) (S e)
def oracle (o x a : Real M) (i : N M) := join x (lower o a i)
def Earliest (o x a : Real M) (i e t : N M) :=
  HaltCert (oracle o x a i) e t ∧ ¬Seen (oracle o x a i) e t
def Event (o x : Real M) (f : Fn M) (h i e n : N M) (a : Real M) :=
  cp i (width h i e) ≤ n ∧ ∃ t, t < n ∧ Earliest o x a i e t ∧ First f o i (width h i e) t a

theorem local_oracle (x : Real M) (h : Prev o i t a b) :
    Agree (oracle o x a i) (oracle o x b i) t := by
  apply agreeJoin
  intro j l
  by_cases g : Lt o (lo j) i
  · rw [lowerBit g,lowerBit g];exact h _ l g
  rw [lowerZero g,lowerZero g]

theorem earliest_move (h : Prev o i t a b) (v : Earliest o x a i e t) :
    Earliest o x b i e t :=
  let q := local_oracle x h
  ⟨haltLocal q (refl _) v.1,fun l => v.2 ((seenLocal q).mpr l)⟩

theorem earliest_unique (h : Prev o i n a b) (u : t < n) (v : m < n)
    (p : Earliest o x a i e t) (q : Earliest o x b i e m) : t = m := by
  have r := local_oracle x h
  rcases total t m with (rfl|l)|l
  · rfl
  · exact (q.2 ⟨t,l,haltLocal r (.inr u) p.1⟩).elim
  exact (p.2 ⟨m,l,haltLocal (fun j l => (r _ l).symm) (.inr v) q.1⟩).elim

theorem ev_unique {h : N M} (p : Prev o i n a b)
    (u : Event o x f h i e n a) (v : Event o x f h i e n b) :
    Same i (width h i e) a b := by
  obtain ⟨_,t,l,z,g⟩ := u
  obtain ⟨_,m,d,q,r⟩ := v
  have j := earliest_unique p l d z q
  subst m
  exact first_unique g r (fun k b => p k (trans b l))

theorem ev_increase {h : N M} (g : Event o x f h i e m a)
    (l : m ≤ n) (v : Agree a b m) : Event o x f h i e n b := by
  obtain ⟨w,t,r,z,q⟩ := g
  have u := v.mono (.inr r)
  have d : Prev o i t a b := fun _ p _ => u _ p
  have j : Good f t b := fun _ p => by rw [← cyl_eq (u.mono p)];exact q.1 _ p
  exact ⟨ll w l,t,tll r l,earliest_move d z,first_move d q j (same_local w v)⟩

theorem lowerPC (u : TLe o x) (w : Computes (bit x) p) (i : Computes (bit x) q)
    (v : Computes (bit x) c) :
    Computes (bit x) (fun k => Cyl (lower o (sample (p k)) (q k)) (c k)) := by
  apply Computes.tab (r:=fun k => bit (lower o (sample (p k)) (q k))) v
  apply ((check_lt u ident.right.left (i.ap ident.left)).choose
    (samplePC (w.ap ident.left) ident.right) (kon 0)).cong
  intro k
  split
  · rename_i t; exact (lowerBit t _).symm
  rename_i t; exact (lowerZero t _).symm

theorem firstTimePC (u : TLe o x) (w : Computes (bit x) p) (i : Computes (bit x) q)
    (e : Computes (bit x) c) (t : Computes (bit x) d) :
    Check (bit x) (fun k => Earliest o x (sample (p k)) (q k) (c k) (d k)) := by
  have g := lowerPC u w i t
  apply ((haltPC g e t).both (seenPC g e t).neg).congr
  intro k
  have l := agreeJoin x (agreeCyl
    (sample_mem (Cyl (lower o (sample (p k)) (q k)) (d k))))
  exact and_congr (Iff.intro (haltLocal (fun j h => (l _ h).symm) (refl _))
    (haltLocal l (refl _))) (not_congr (seenLocal l).symm)

theorem seenLowerPC (u : TLe o x) (w : Computes (bit x) p) (i : Computes (bit x) q)
    (e : Computes (bit x) c) (t : Computes (bit x) d) :
    Check (bit x) (fun k => Seen (oracle o x (sample (p k)) (q k)) (c k) (d k)) :=
  (seenPC (lowerPC u w i t) e t).congr
    (fun _ => (seenLocal (agreeJoin x (agreeCyl (sample_mem _)))).symm)

theorem widthPC (a : Computes s p) (b : Computes s q) (g : Computes s c) :
    Computes s (fun k => width (p k) (q k) (c k)) :=
  (a.succ.add b.succ).add g.succ

variable {d₁ d₂ : Fn M}
theorem eventPC (u : TLe o x) (v : Computes (bit x) f)
    (h : Computes (bit x) p) (i : Computes (bit x) q)
    (e : Computes (bit x) c) (n : Computes (bit x) d₁) (w : Computes (bit x) d₂) :
    Check (bit x) (fun k => Event o x f (p k) (q k) (c k) (d₁ k) (sample (d₂ k))) := by
  have l := widthPC h i e
  apply (Check.le (i.pair l) n).both
  apply checkSome _ n
  exact (firstTimePC u (w.ap ident.left) (i.ap ident.left) (e.ap ident.left) ident.right).both
    (firstPC u v (i.ap ident.left) (l.ap ident.left) ident.right (w.ap ident.left))

def Paid (o x : Real M) (f : Fn M) (h w : N M) :=
  ∃ i, i < lo w ∧ ∃ e, e < lo w ∧ Event o x f h i e (lo w) (sample w)

theorem paidPC (u : TLe o x) (v : Computes (bit x) f) :
    Check (bit x) (fun k => Paid o x f (lo k) (hi k)) := by
  apply checkSome _ ident.right.left
  apply checkSome _ ident.left.right.left
  exact eventPC u v ident.left.left.left ident.left.right ident.right
    ident.left.left.right.left ident.left.left.right

def printTest (o x : Real M) (f : Fn M) (k : N M) :=
  if Paid o x f (lo k) (hi k) then cp 1 (hi k) else cp 0 0

theorem printPC (u : TLe o x) (v : Computes (bit x) f) :
    Computes (bit x) (printTest o x f) :=
  (paidPC u v).choose ((kon 1).pair ident.right) (kon _)

theorem emitted (h : Enumerates (printTest o x f) z) (j w : N M) :
    Mark z j w ↔ Paid o x f j w := by
  rw [h]
  simp only [printTest,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,g⟩
    split at g
    · rw [← (cp_inj g).2];assumption
    exact (nz (cp_inj g).1.symm).elim
  exact fun u => ⟨w,ite_eq_left u⟩

end MartinLR.Wang
