import MartinLR.Wang.Columns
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

def Prev (o : Real M) (i t : N M) (a b : Real M) :=
  ∀ j, j < t → Lt o (lo j) i → bit a j = bit b j

def Good (f : Fn M) (t : N M) (a : Real M) :=
  ∀ j, j ≤ t → f (Cyl a j) ≠ 0

def Live (f : Fn M) (o : Real M) (i t : N M) (a z : Real M) :=
  Good f t z ∧ Prev o i t a z

def Same (i n : N M) (a b : Real M) :=
  ∀ j, j < n → bit a (cp i j) = bit b (cp i j)

def Smaller (i n : N M) (a b : Real M) :=
  ∃ j, j < n ∧ Same i j a b ∧ bit a (cp i j) = 0 ∧ bit b (cp i j) = 1

def Beaten (f : Fn M) (o : Real M) (i n t : N M) (a b : Real M) :=
  ∃ z, Live f o i t a z ∧ Smaller i n z b

def First (f : Fn M) (o : Real M) (i n t : N M) (a : Real M) :=
  Good f t a ∧ ¬Beaten f o i n t a a

theorem prevD (o : Real M) (i : Num A I) (t : Num A J) (a : RV A X) (b : RV A Y) :
    D A (fun v => Prev o (I v) (J v) (X v) (Y v)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt t.up).imp ((ltD (RV.const _) j.lo i.up).imp
    ((bitD a.up j).eq (bitD b.up j)))

theorem goodD (u : Inside f) (t : Num A I) (a : RV A X) :
    D A (fun v => Good f (I v) (X v)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.le t.up).imp ((((FnV.fixed u).call (cylD a.up j)).eq (Num.const _)).neg)

theorem liveD (u : Inside f) (o : Real M) (i : Num A I) (t : Num A J) (a : RV A X) (b : RV A Y) :
    D A (fun v => Live f o (I v) (J v) (X v) (Y v)) :=
  (goodD u t b).and (prevD o i t a b)

theorem sameD (i : Num A I) (n : Num A J) (a : RV A X) (b : RV A Y) :
    D A (fun v => Same (I v) (J v) (X v) (Y v)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt n.up).imp ((bitD a.up (i.up.cp j)).eq (bitD b.up (i.up.cp j)))

theorem smallerD (i : Num A I) (n : Num A J) (a : RV A X) (b : RV A Y) :
    D A (fun v => Smaller (I v) (J v) (X v) (Y v)) := by
  apply D.exN
  let j := Num.norm (V.last A)
  exact (j.lt n.up).and ((sameD i.up j a.up b.up).and
    (((bitD a.up (i.up.cp j)).eq (Num.const _)).and ((bitD b.up (i.up.cp j)).eq (Num.const _))))

theorem same_iff (i n : N M) (a b : Real M) :
    Same i n a b ↔ ¬Smaller i n a b ∧ ¬Smaller i n b a := by
  have no {a b : Real M} (e : Same i n a b) : ¬Smaller i n a b := by
    rintro ⟨j,u,_,l,r⟩
    exact nz (r.symm.trans ((e j u).symm.trans l))
  refine ⟨fun e => ⟨no e,no (fun j u => (e j u).symm)⟩,fun p => ?_⟩
  intro j l
  apply Classical.byContradiction
  intro q
  let P := fun k => bit a (cp i k) ≠ bit b (cp i k)
  have d : LocalPred M P := fun k =>
    ((bitD (RV.const _) ((Num.const _).cp k)).eq (bitD (RV.const _) ((Num.const _).cp k))).neg
  let k := minim P
  have z := min_spec (P:=P) d ⟨_,q⟩
  have lk : k < n := llt ((total k j).resolve_right (fun t => z.2 _ t q)) l
  have e : Same i k a b := fun j t => not_not.mp (z.2 j t)
  have v (w : Real M) : bit w (cp i k) = 0 ∨ bit w (cp i k) = 1 := by unfold bit;split <;> simp
  rcases v a with u|u <;> rcases v b with t|t
  · exact z.1 (u.trans t.symm)
  · exact p.1 ⟨k,lk,e,u,t⟩
  · exact p.2 ⟨k,lk,fun j g => (e _ g).symm,t,u⟩
  exact z.1 (u.trans t.symm)

theorem row_lt (i : N M) (a : j < n) : cp i j < cp i n := cp_lt (strictR i a)

theorem same_local (t : cp i n ≤ m) (a : Agree z y m) : Same i n z y :=
  fun _ l => a _ (tll (row_lt _ l) t)

theorem live_local (q : Live f o i t a z) (g : Agree z y t) : Live f o i t a y :=
  ⟨fun _ p => by rw [← cyl_eq (g.mono p)]; exact q.1 _ p, fun _ l p => (q.2 _ l p).trans (g _ l)⟩

theorem smaller_local (a : Smaller i n z y) (g : Same i n z x) : Smaller i n x y := by
  obtain ⟨j,l,r,u,v⟩ := a
  exact ⟨j,l,fun k t => (g _ (trans t l)).symm.trans (r _ t),(g _ l).symm.trans u,v⟩

theorem prev_move (p : Prev o i t a b) (l : Live f o i t b z) : Live f o i t a z :=
  ⟨l.1,fun j h v => (p _ h v).trans (l.2 j h v)⟩

theorem first_move (p : Prev o i t a b) (e : First f o i n t a) (q : Good f t b)
    (v : Same i n a b) : First f o i n t b := by
  refine ⟨q,fun ⟨z,l,j,h,g,a',b'⟩ => ?_⟩
  exact e.2 ⟨z,prev_move p l,j,h,fun k u => (g _ u).trans (v k (trans u h)).symm,
    a',(v _ h).trans b'⟩

theorem first_unique (e : First f o i n t a) (q : First f o i n t b) (p : Prev o i t a b) :
    Same i n a b :=
  (same_iff _ _ _ _).mpr ⟨fun g => q.2 ⟨a,⟨e.1,fun _ l v => (p _ l v).symm⟩,g⟩,
    fun g => e.2 ⟨b,⟨q.1,p⟩,g⟩⟩

theorem live_mono (h : m ≤ t) (v : Live f o i t a b) : Live f o i m a b :=
  ⟨fun _ p => v.1 _ (ll p h),fun _ l => v.2 _ (tll l h)⟩

theorem first_mono (p : First f o i n m a) (h : m ≤ t) (g : Good f t a) :
    First f o i n t a :=
  ⟨g,fun ⟨y,l,v⟩ => p.2 ⟨y,live_mono h l,v⟩⟩

/-- At any row and any internal length the real prefix is eventually
the lexicographically first surviving one, including for limit rows. -/
theorem stabilizes {P : Real M → Prop} (u : Inside f)
    (p : ∀ z, P z ↔ ∀ n, f (Cyl z n) ≠ 0)
    (v : Marks.Minimum (bits o) P a) (i n : N M) :
    ∃ t, First f o i n t a := by
  let Q := fun y t => Live f o i t a y ∧ Smaller i n y a
  have d : SliceD M Q := fun y t =>
    (liveD u o (Num.const i) t (RV.const a) y).and (smallerD (Num.const i) (Num.const n) y (RV.const a))
  have c (y t) (z : ¬Q y t) : ∃ m, ∀ b, Agree y b m → ¬Q b t := by
    refine ⟨plus t (cp i n),fun b g q => z ?_⟩
    have r : Agree b y (plus t (cp i n)) := fun _ l => (g _ l).symm
    exact ⟨live_local q.1 (r.mono (leP _ _)),smaller_local q.2 (same_local (leQ _ _) r)⟩
  apply Classical.byContradiction
  intro h
  have m (t) : ∃ y, Q y t :=
    Classical.byContradiction fun e => h ⟨t,fun j _ => (p a).mp v.1 j,e⟩
  obtain ⟨y,w⟩ := compact (Q:=Q) d
    (fun _ _ _ l g => ⟨live_mono l g.1,g.2⟩) c m
  have py := (p y).mpr (fun j => (w j).1.1 j (refl _))
  obtain ⟨j,_,q,b,g⟩ := (w 0).2
  suffices l : ∀ k, Lt (bits o) k (cp i j) → bit a k = bit y k from
    nz ((v.2 _ _ py l g).symm.trans b)
  intro k l
  rw [bit_order,lo_cp,hi_cp] at l
  rcases l with l|⟨l,t⟩
  · exact (w (S k)).1.2 k (next _) l
  have e : cp i (hi k) = k := by rw [← l,lohi]
  have r := q _ t
  rw [e] at r
  exact r.symm

end MartinLR.Wang
