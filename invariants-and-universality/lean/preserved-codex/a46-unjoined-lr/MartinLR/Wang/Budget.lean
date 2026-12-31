import MartinLR.Wang.Halt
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

/-- Replace the first L bits in one row and keep all other positions. -/
def overwrite (i L w j : N M) :=
  if lo j = i ∧ hi j < L then bit (sample (hi w)) (hi j) else bit (sample (lo w)) j

def patch (i L w : N M) := tape (overwrite i L w)

theorem overwriteD (i L : N M) (w : Num A I) (j : Num A J) :
    Num A (fun z => overwrite i L (I z) (J z)) :=
  Num.cond ((j.lo.eq (Num.const _)).and (j.hi.lt (Num.const _)))
    (bitD (sampleD w.hi) j.hi) (bitD (sampleD w.lo) j)

theorem patchD (i L : N M) (u : Num A I) : RV A (fun z => patch i L (I z)) :=
  FnV.tape (overwriteD i L u.up (Num.norm (V.last A)))

theorem patch_bit (i L w j : N M) : bit (patch i L w) j = overwrite i L w j := by
  have d : Inside (overwrite i L w) :=
    graph_exists (overwriteD i L (Num.const _) (Num.norm (V.root M)))
  rw [patch,d.bit_tape]
  unfold overwrite
  split <;> exact bit_bool _ _

theorem patch_keep (u : ¬(lo j = i ∧ hi j < k)) (w : N M) :
    bit (patch i k w) j = bit (sample (lo w)) j := by
  rw [patch_bit,overwrite,ite_eq_right u]

theorem patch_put (u : j < k) (w : N M) :
    bit (patch i k w) (cp i j) = bit (sample (hi w)) j := by
  rw [patch_bit,overwrite,lo_cp,hi_cp,ite_eq_left ⟨rfl,u⟩]

def Cells (o x : Real M) (f : Fn M) (h n i e w : N M) :=
  Level n w ∧ Event o x f h i e n (sample w)

variable {H : N M}

theorem cellsD (u : TLe o x) (v : Computes (bit x) f) (H n : N M)
    (i : Num A I) (e : Num A J) (w : Num A K) :
    D A (fun z => Cells o x f H n (I z) (J z) (K z)) := by
  apply D.and (levelD (Num.const _) w)
  have k := eventPC u v (kon H) ident.left ident.right.left (kon n) ident.right.right
  simpa only [lo_cp,hi_cp] using k.localPred (i.cp (e.cp w))

theorem cells_seq (u : TLe o x) (v : Computes (bit x) f) (H n i : N M) :
    SeqDef M (Cells o x f H n i) :=
  fun e w => cellsD u v H n (Num.const _) e w

theorem pair_data {P : N M → Prop} (u : Copies P k w) : P (lo w) ∧ Level k (hi w) := by
  obtain ⟨a,b,rfl,g,q⟩ := u
  rw [lo_cp,hi_cp]; exact ⟨g,q⟩

theorem levelUnique (p : Level n u) (q : Level n v) (l : Agree (sample u) (sample v) n) :
    u = v := ((level_iff _ _).mp p).trans ((cyl_eq l).trans ((level_iff _ _).mp q).symm)

theorem patch_injective (o' : Well o)
    (a : Copies (Cells o x f H n i e) (width H i e) u)
    (b : Copies (Cells o x f H n i e) (width H i e) v)
    (d : Cyl (patch i (width H i e) u) n = Cyl (patch i (width H i e) v) n) :
    u = v := by
  let L := width H i e
  have same : Agree (patch i L u) (patch i L v) n := agreeCyl (by
    change InCyl _ (Cyl (patch i (width H i e) u) n)
    rw [d]; exact own _ _)
  obtain ⟨⟨lu,eu⟩,ru⟩ := pair_data a
  obtain ⟨⟨lv,ev⟩,rv⟩ := pair_data b
  have keep (j) (l : j < n) (g : ¬(lo j = i ∧ hi j < L)) :
      bit (sample (lo u)) j = bit (sample (lo v)) j :=
    ((patch_keep g u).symm.trans (same j l)).trans (patch_keep g v)
  have p : Prev o i n (sample (lo u)) (sample (lo v)) := by
    intro j l r
    exact keep j l (fun g => o'.1.2.1 i (g.1 ▸ r))
  have eq := ev_unique p eu ev
  have h : lo u = lo v := by
    apply levelUnique lu lv
    intro j l
    by_cases g : lo j = i ∧ hi j < L
    · have t := eq (hi j) g.2
      rw [← g.1,lohi] at t
      exact t
    exact keep _ l g
  have t : hi u = hi v := by
    apply levelUnique ru rv
    intro j l
    have v' := same _ (tll (row_lt i l) eu.1)
    rw [patch_put l,patch_put l] at v'
    exact v'
  have e := lohi u
  rw [h,t,lohi] at e
  exact e.symm

/-- A simultaneous count over all finite schedules for a *single*
row and halt. The injected word forgets the original prefix, since it
is forced by the remaining bits at the first halting certificate. -/
theorem price (o' : Well o) (u : TLe o x) (v : Computes (bit x) f)
    (H n i e : N M) :
    stretch (count (Cells o x f H n i e)) (width H i e) ≤ pow n := by
  have d : LocalPred M (Cells o x f H n i e) := fun j => cellsD u v H n (Num.const i) (Num.const e) j
  have t := finite_level (P:=Cells o x f H n i e) (n:=n) d (fun _ z => z.1)
  have g : Inside (fun w => Cyl (patch i (width H i e) w) n) :=
    graph_exists (cylD (patchD _ _ (Num.norm (V.root _))) (Num.const _))
  exact (copy_count d t _).le (level_count n) g (fun _ _ => ⟨_,rfl⟩)
    (fun _ _ a b => patch_injective o' a b)

theorem cost (o' : Well o) (u : TLe o x) (v : Computes (bit x) f)
    (r : Enumerates (printTest o x f) z) : Budget z := by
  intro h n
  let Q := fun i => Rows (Cells o x f h n i) n
  have d : SeqDef M Q := by
    intro Γ A I J i w
    apply D.exN
    let e := Num.norm (V.last A)
    exact (e.lt (Num.const _)).and (cellsD u v h n i.up e w.up)
  have l : ∀ i w, Q i w → Level n w := fun _ _ ⟨_,_,t⟩ => t.1
  have q (i) : stretch (count (Q i)) (plus (S h) (S i)) ≤ pow n :=
    geom_sum (F:=Cells o x f h n i) (cells_seq u v h n i) (fun _ _ b => b.1)
      (price o' u v h n i) n
  apply ll _ (geom_sum (F:=Q) d l q n)
  apply stretch_mono
  apply (hit_count z h n).subset (rows_card (F:=Q) d l n)
  rintro _ ⟨a,rfl,w,t,m,c⟩
  obtain ⟨i,b,e,j,g⟩ := (emitted r h w).mp m
  have y := agreeCyl (sample_mem (Cyl a n))
  have p : Agree (sample w) (sample (Cyl a n)) (lo w) :=
    fun k v => ((sample_mem w).same c k v).trans (y k (tll v t))
  exact ⟨i,tll b t,e,tll j t,⟨a,rfl⟩,ev_increase g t p⟩

end MartinLR.Wang
