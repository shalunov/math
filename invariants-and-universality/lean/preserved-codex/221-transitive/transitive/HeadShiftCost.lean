import HeadShiftTree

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
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open IU821Internal (Piece Works onSet omitSet yesSet IFun IPred tiny)
open RawBudgetGame (Word)
open Filter Topology

theorem clopen_local {U : Set Tape} (k : ℕ)
    (h : ∀ x y, x ∈ U → Agree k x y → y ∈ U) : IsClopen U := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨PiNat.cylinder y k,fun z hz t => hy (h z y t (PiNat.mem_cylinder_iff.mp hz)),
      PiNat.isOpen_cylinder _ _ _,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨PiNat.cylinder y k,fun z hz =>
      h y z hy (fun i hi => (PiNat.mem_cylinder_iff.mp hz i hi).symm),
      PiNat.isOpen_cylinder _ _ _,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩

theorem xor_agree {k : ℕ} {x y u v : Tape} (a : Agree k x u) (b : Agree k y v) :
    Agree k (rawXor x y) (rawXor u v) := by
  intro i hi
  unfold rawXor
  rw [a i hi,b i hi]

theorem agree_symm {k : ℕ} {x y : Tape} (a : Agree k x y) : Agree k y x :=
  fun i hi => (a i hi).symm

theorem agree_self (k : ℕ) (x : Tape) : Agree k x x := fun _ _ => rfl

theorem codeXor {r t : α → Tape} (hr : V T (fun a => IU1082.real (r a)))
    (ht : V T (fun a => IU1082.real (t a))) :
    V T (fun a => IU1082.real (rawXor (r a) (t a))) := by
  apply V.real
  have i := Num.last T
  apply ((i.v.mem (hr.up (N Z))).iff (i.v.mem (ht.up (N Z)))).not.congr
  intro p
  rw [IU1082.mem_real,IU1082.mem_real]
  unfold rawXor
  cases r p.1 p.2 <;> cases t p.1 p.2 <;> decide

namespace Window
variable (W : Window Z)

def test (n k : ℕ) (g : Tape) := {r : Tape | ¬ W.reject n k r (rawXor g r)}

theorem test_subset {n k l : ℕ} {g h : Tape} (le : k ≤ l) (a : Agree k g h) :
    W.test n l h ⊆ W.test n k g :=
  fun _ hr bad => hr (W.reject_grows bad le (agree_self _ _) (xor_agree a (agree_self _ _)))

theorem test_clopen (n k : ℕ) (g : Tape) : IsClopen (W.test n k g) :=
  clopen_local k fun _ _ hx a bad =>
    hx (W.reject_grows bad le_rfl (agree_symm a) (xor_agree (agree_self _ _) (agree_symm a)))

def low (a n p q : ℕ) :=
  Freezes p q ∧ fairHaar (W.test n q.unpair.1 (flips q)) ≤ tiny (a+(n+1))

theorem codeLow (a : ℕ) :
    D (((N Z).prod (N Z)).prod (N Z)) (fun t => W.low a t.1.1 t.1.2 t.2) := by
  let P := (N Z).prod (N Z)
  let H := P.prod (N Z)
  let G := H.prod (N Z)
  let R₀ := Box.real Z
  have n : Num H (fun p => p.1.1) := (V.fst (N Z) (N Z)).up (N Z)
  have p := (Num.last (N Z)).up (N Z)
  have q := Num.last P
  have b := (Num.last H).up R₀
  have x : V (G.prod R₀) (fun t => IU1082.real t.2.val) := V.snd G R₀
  have u := (n.up (N Z)).up R₀
  have t := (q.up (N Z)).up R₀
  have r := W.reject_code x (codeFlip x t) u t.left
  have v := codeBan (z:=Prod.snd) ((Num.const a).add u.succ) b x
  have y := D.some (N Z) (D.each R₀ (r.not.imp v))
  apply ((codeFreezes p q).and y).congr
  intro z
  exact and_congr Iff.rfl
    (small_clopen Z (W.test_clopen z.1.1 z.2.unpair.1 (flips z.2)) (a+(z.1.1+1))).symm

theorem low_limit (a d : ℕ) (go : ∀ n p, ∃ q, W.low a n p q) :
    ∃ g : R M, LocallyFinite g.val ∧ (∀ i < d, g.val i = false) ∧
      ∃ L : HistFn, Num (N Z) L ∧ ∀ n, fairHaar (W.test n (L n) g.val) ≤ tiny (a+(n+1)) := by
  let H := (N Z).prod (N Z)
  let step := fun n p q => W.low a n p q ∧ Still d q
  have e := (W.codeLow a).and (codeStill d (Num.last H))
  have start : Still d (Nat.pair d 0) := by simp [Still,flips]
  have adv (n p : ℕ) (hp : Still d p) : ∃ q, step n p q := by
    obtain ⟨q,hq⟩ := go n p
    exact ⟨q,hq,still_next hp hq.1⟩
  obtain ⟨c,hc,hp,h⟩ := branch (Still d) _ start step e adv (fun _ _ _ t => t.2)
  obtain ⟨g,hg,fix⟩ := freeze_limit hc (fun i => (h i).1.1)
  have le (i : ℕ) : i.unpair.1 ≤ i := by simpa using Nat.left_le_pair i.unpair.1 i.unpair.2
  have j : Num (N Z) id := V.self _
  refine ⟨g,hg,fun i hi => ?_,fun n => (c (n+1)).unpair.1,
    (hc.comp (f:=Nat.succ) j.succ.v).left,fun n => ?_⟩
  · have lt := (le _).trans_lt hi
    exact (fix 0 i (lt.trans_le (hp 0).1)).trans ((hp 0).2 i lt)
  · have t : Agree (c (n+1)).unpair.1 (flips (c (n+1))) g.val :=
      fun i hi => (fix (n+1) i ((le _).trans_lt hi)).symm
    exact (measure_mono (W.test_subset le_rfl t)).trans (h n).1.2

end Window
end InternalRHead
