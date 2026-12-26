import HeadSeparation

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

def Tied (n k : ℕ) (x y : Tape) := ∀ j ≥ k, j.unpair.1 < n → x j = y j
def TieStep (n k c d : ℕ) := ∀ j ≥ k, j < width c → j.unpair.1 < n →
  prefixOf c j = prefixOf d j

def Stretch (s : HistFn) (n a c : ℕ) :=
  Longer a c ∧ Need s n (width c) (prefixOf c)

def SeparateStep (M : U) (s : HistFn) (n i j : ℕ) :=
  Stretch s n i.unpair.1 j.unpair.1 ∧ Stretch s n i.unpair.2 j.unpair.2 ∧
  width j.unpair.1 = width j.unpair.2 ∧
  TieStep n (width i.unpair.1) j.unpair.1 j.unpair.2 ∧ Apart M s n j.unpair.1 j.unpair.2

theorem codeTie {u v : α → ℕ} (hn : Num T x) (hk : Num T y)
    (hc : Num T u) (hd : Num T v) :
    D T (fun a => TieStep (x a) (y a) (u a) (v a)) := by
  have j := Num.last T
  have bits := sameBool (codePrefix (hc.up (N Z)) j) (codePrefix (hd.up (N Z)) j)
  exact D.each (N Z) (((hk.up (N Z)).le j).imp ((j.lt ((codeWidth hc).up (N Z))).imp
    ((j.left.lt (hn.up (N Z))).imp bits)))

theorem codeStretch {s : HistFn} {u : α → ℕ} (hs : seqCode s ∈ M) (hn : Num T u)
    (ha : Num T x) (hc : Num T y) : D T (fun a => Stretch s (u a) (x a) (y a)) :=
  (codeLonger ha hc).and (codeNeed hs hn (codeWidth hc) (prefix_code hc))

theorem codeSeparate (Z : TransitiveZF M) {s : HistFn} (hs : seqCode s ∈ M) :
    D (((N Z).prod (N Z)).prod (N Z))
      (fun p => SeparateStep M s p.1.1 p.1.2 p.2) := by
  let P := (N Z).prod (N Z)
  have n : Num (P.prod (N Z)) (fun t => t.1.1) := (V.fst (N Z) (N Z)).up (N Z)
  have i := (Num.last (N Z)).up (N Z)
  have j := Num.last P
  exact (codeStretch hs n i.left j.left).and ((codeStretch hs n i.right j.right).and
    (((codeWidth j.left).eq (codeWidth j.right)).and
      ((codeTie n (codeWidth i.left) j.left j.right).and (codeApart hs n j.left j.right))))

theorem exact_width (x : Tape) (l : ℕ) : ∃ c, width c = l+1 ∧ Fits c x := by
  obtain ⟨m,hm⟩ := mask x (l+1)
  let d := Nat.pair l (Nat.pair m 0)
  have e : d.unpair.1 = l := by simp [d]
  have h : width (push 0 d) = l+1 := by rw [width_push,e,width_zero,zero_add]
  refine ⟨push 0 d,h,fun j hj => ?_⟩
  rw [h] at hj
  have t := fresh_push 0 d j (by rwa [e])
  rw [width_zero,zero_add] at t
  rw [t]
  simpa only [d,Nat.unpair_pair] using (hm j hj).symm

theorem stretch_of {s : HistFn} {a c n k : ℕ} {x : Tape} (ha : Fits a x)
    (hc : Fits c x) (lt : width a < width c) (hn : Need s n k x) (le : k ≤ width c) :
    Stretch s n a c :=
  ⟨⟨lt,fun i hi => (hc i (hi.trans lt)).symm.trans (ha i hi)⟩,
    need_shift hn le (fun i hi => (hc i (hi.trans_le le)).symm)⟩

theorem separate_of {s : HistFn} {n a b : ℕ} {x y : R M}
    (hx : Regular s x.val) (hy : Regular s y.val)
    (ha : Fits a x.val) (hb : Fits b y.val) (tie : Tied n (width a) x.val y.val)
    (ne : ¬ Coincide s n x.val y.val) :
    ∃ j, SeparateStep M s n (Nat.pair a b) j := by
  obtain ⟨k,hk⟩ := force_apart (x:=x) (y:=y) hx hy ne
  obtain ⟨u,hu⟩ := hx n
  obtain ⟨v,hv⟩ := hy n
  let l := k+u+v+width a+width b
  obtain ⟨c,hc,fc⟩ := exact_width x.val l
  obtain ⟨d,hd,fd⟩ := exact_width y.val l
  refine ⟨Nat.pair c d,?_⟩
  simp only [SeparateStep,Nat.unpair_pair]
  unfold l at hc hd
  refine ⟨stretch_of ha fc (by omega) hu (by omega),
    stretch_of hb fd (by omega) hv (by omega),by omega,?_,hk c d (by omega) (by omega) fc fd⟩
  intro j hj lt row
  exact (fc j lt).symm.trans ((tie j hj row).trans (fd j (by omega)))

end InternalRHead
