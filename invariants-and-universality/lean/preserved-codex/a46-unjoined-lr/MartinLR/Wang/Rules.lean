import MartinLR.Hyp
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

def Tri (x : Real M) (R : N M → N M → N M → Prop) :=
  ∀ {a b c : Fn M}, Computes (bit x) a → Computes (bit x) b → Computes (bit x) c →
    Check (bit x) (fun j => R (a j) (b j) (c j))

variable {T R : N M → N M → N M → Prop}

theorem Tri.defn (h : Tri x R) (i : Num A I) (j : Num A J) (k : Num A K) :
    D A (fun z => R (I z) (J z) (K z)) := by
  simpa only [lo_cp,hi_cp] using
    (h ident.left ident.right.left ident.right.right).localPred (i.cp (j.cp k))

def Through (o : Real M) (i j : N M) := j = i ∨ Lt o j i

def Fits (o : Real M) (i w : N M) (a : Real M) :=
  ∀ j, j < lo w → Through o i (lo j) → bit (sample w) j = bit a j

theorem throughD (o : Real M) (i : Num A I) (j : Num A J) :
    D A (fun z => Through o (I z) (J z)) :=
  (j.eq i).or (ltD (RV.const _) j i)

theorem fitsD (o : Real M) (i : Num A I) (w : Num A J) (a : RV A X) :
    D A (fun z => Fits o (I z) (J z) (X z)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt w.up.lo).imp ((throughD o i.up j.lo).imp
    ((bitD (sampleD w.up) j).eq (bitD a.up j)))

theorem throughPC (u : TLe o x) (i : Computes (bit x) p) (j : Computes (bit x) q) :
    Check (bit x) (fun z => Through o (p z) (q z)) := by
  apply (impliesPC (Check.eq j i).neg (check_lt u j i)).congr
  intro z
  by_cases a : q z = p z <;> simp [Through,a]

theorem fitsPC (u : TLe o x) (i : Computes (bit x) p) (w : Computes (bit x) q)
    (r : Computes (bit x) c) :
    Check (bit x) (fun z => Fits o (p z) (q z) (sample (c z))) := by
  apply checkEvery _ w.left
  exact impliesPC (throughPC u (i.ap ident.left) ident.right.left)
    (Check.eq (samplePC (w.ap ident.left) ident.right) (samplePC (r.ap ident.left) ident.right))

theorem lohi (i : N M) : cp (lo i) (hi i) = i :=
  RR.Internal.Listing.Lottery.Shift.full_pair _

theorem lowerBit (a : Lt o (lo k) i) (z : Real M) : bit (lower o z i) k = bit z k :=
  same_bit ((lower_iff _ _ _ _).trans (and_iff_right a))

theorem lowerZero (a : ¬Lt o (lo k) i) (z : Real M) : bit (lower o z i) k = 0 := by
  have e : ¬ bit (lower o z i) k = 1 := fun t => a ((lower_iff _ _ _ _).mp t).1
  exact ite_eq_right (fun t => e (bit_one.mpr t))

theorem fits_cyl (o : Real M) (i : N M) (z : Real M) (n : N M) :
    Fits o i (Cyl z n) z := by
  intro j t _
  rw [Cyl,lo_tab] at t
  exact (agreeCyl (sample_mem (Cyl z n)) _ t).symm

theorem fits_lower {Z' : Real M} (h : Well o) (l : Lt o j i) (v : lo w ≤ n) :
    Fits o j w (sample (Cyl (lower o Z' i) n)) ↔ Fits o j w Z' := by
  have eq (k) (a : k < lo w) (e : Through o j (lo k)) :
      bit (sample (Cyl (lower o Z' i) n)) k = bit Z' k := by
    have t : Lt o (lo k) i := e.elim (fun p => p.symm ▸ l) (fun u => h.1.2.2.1 _ _ _ u l)
    exact (agreeCyl (sample_mem _) k (tll a v)).symm.trans (lowerBit t _)
  exact ⟨fun p k a e => (p _ a e).trans (eq _ a e),
    fun p k a e => (p _ a e).trans (eq _ a e).symm⟩

/-- A co-c.e. test of a proposed bit and witness relative to the earlier
rows. T receives the address, the proposed bit paired with a witness and
an initial word of the lower array. -/
def Decision (o a : Real M) (T : N M → N M → N M → Prop) :=
  ∀ j b, bit a j = b ↔ ∃ d, ¬∃ n, T j (cp b d) (Cyl (lower o a (lo j)) n)

/-- Finite witnesses certifying negative answers to the jump at each
row. Only rows through that row may be inspected. -/
def Negative (o x z : Real M) (R : N M → N M → N M → Prop) :=
  ∀ i e, ¬Halts (join x (lower o z i)) e ↔ ∃ w, R i e w ∧ Fits o i w z

def askAt (e j a : N M) := cp e (cp e (cp j a))

def Witness (o : Real M) (R : N M → N M → N M → Prop)
    (e j b v : N M) (z : Real M) :=
  R (lo j) (askAt e j (cp b (lo v))) (hi v) ∧ Fits o (lo j) (hi v) z

theorem witnessD (u : Tri x R) (o : Real M) (e : N M) (j : Num A I)
    (b : Num A J) (v : Num A K) (d : RV A X) :
    D A (fun a => Witness o R e (I a) (J a) (K a) (X a)) :=
  let q := Num.const (A:=A) e
  (u.defn j.lo (q.cp (q.cp (j.cp (b.cp v.lo)))) v.hi).and (fitsD _ j.lo v.hi d)

theorem witnessPC (u : Tri x R) (t : TLe o x) (e : Computes (bit x) s)
    (j : Computes (bit x) p) (b : Computes (bit x) q) (v : Computes (bit x) c)
    (w : Computes (bit x) d) :
    Check (bit x) (fun a => Witness o R (s a) (p a) (q a) (c a) (sample (d a))) :=
  (u j.left (e.pair (e.pair (j.pair (b.pair v.left)))) v.right).both
    (fitsPC t j.left v.right w)

theorem bounded {P : N M → N M → Prop} (d : RelD M P) (n : N M)
    (g : ∀ i, i < n → ∃ r, P i r) : ∃ k, ∀ i, i < n → ∃ r, r < k ∧ P i r := by
  apply D.ind (r:=fun j => j ≤ n → ∃ k, ∀ i, i < j → ∃ r, r < k ∧ P i r) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    apply D.imp (j.le (Num.const _));apply D.exN;apply D.allN
    let k := (Num.norm (V.last (base M))).up
    let i := Num.norm (V.last (base M).up)
    apply D.imp (i.lt j.up.up);apply D.exN
    let r := Num.norm (V.last (base M).up.up)
    exact (r.lt k.up).and (d i.up r)
  · exact fun _ => ⟨0,fun i l => (lt0 _ l).elim⟩
  rintro j ih l
  obtain ⟨k,v⟩ := ih (ll (.inr (next _)) l)
  obtain ⟨r,q⟩ := g j (Sle.mp l)
  refine ⟨S (plus k r),fun i t => ?_⟩
  rcases ltS.mp t with rfl|t
  · exact ⟨r,ltS.mpr (leQ _ _),q⟩
  obtain ⟨u,p,b⟩ := v _ t
  exact ⟨u,ltS.mpr (ll (.inr p) (leP _ _)),b⟩

end MartinLR.Wang
