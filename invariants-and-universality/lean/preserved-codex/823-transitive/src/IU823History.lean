import IU823Words
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 260000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g h : δ → Baire}

theorem Num.pred (h : Num A n) : Num A (fun x => (n x).pred) := by
  apply Num.of_def
  have j := Num.last A
  have i := h.up (N Z)
  apply (((i.eq (Num.const 0)).and (j.eq (Num.const 0))).or (j.succ.eq i)).congr
  rintro ⟨x,y⟩
  change (n x = 0 ∧ y = 0 ∨ y + 1 = n x) ↔ y = (n x).pred
  rw [Nat.pred_eq_sub_one]; omega

theorem Num.sub (h : Num A n) (j : Num A m) : Num A (fun x => n x - m x) := by
  apply (Num.iter (s:=fun _ _ k => k.pred) j h (Num.last _).pred).congr
  intro x
  induction m x with
  | zero => rfl
  | succ k ih =>
    change Nat.pred _ = _
    rw [ih,Nat.pred_eq_sub_one]; omega

theorem Num.get (h : Num A n) (j : Num A m) :
    Num A (fun x => IU823.get (n x) (m x)) :=
  (Num.iter (s:=fun _ _ k => k.unpair.2)
    ((h.left.sub (Num.const 1)).sub j) h.right (Num.last _).right).left

def prefixCode (w : ℕ) := hist (fun i : Fin (size w) => get w i.val)
theorem prefix_sub (w : ℕ) : prefixCode w ⊆ ZFSet.prod om om := by
  intro z hz
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range.mpr ⟨_,rfl⟩,ZFSet.mem_range.mpr ⟨_,rfl⟩⟩

theorem at_prefix {w i k : ℕ} :
    At (prefixCode w) i k ↔ i < size w ∧ get w i = k := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := ZFSet.mem_range.mp h
    obtain ⟨a,b⟩ := ZFSet.pair_injective e
    have e' : j.val = i := IU1082.nat_injective a
    subst i
    exact ⟨j.isLt,IU1082.nat_injective b⟩
  · rintro ⟨hi,rfl⟩
    exact ZFSet.mem_range.mpr ⟨⟨i,hi⟩,rfl⟩

theorem prefix_tab (p : Baire) (n : ℕ) :
    prefixCode (tab n p) = hist (fun i : Fin n => p i.val) := by
  apply ZFSet.ext
  intro t
  rw [hist,ZFSet.mem_range]
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    have hi : i.val < n := by simpa only [size_tab] using i.isLt
    exact ⟨⟨i.val,hi⟩,by simp only [get_tab p hi]⟩
  · rintro ⟨i,rfl⟩
    exact at_prefix.mpr ⟨by rw [size_tab]; exact i.isLt,get_tab p i.isLt⟩

theorem Num.header (h : Num A n) : V A (fun a => prefixCode (n a)) := by
  apply V.subset (grid Z) (fun _ => prefix_sub _)
  have i : Num (A.prod (grid Z)) (fun x => x.2.1) :=
    (V.fst (N Z) (N Z)).comp (r:=Prod.snd) (V.snd A (grid Z))
  have j : Num (A.prod (grid Z)) (fun x => x.2.2) :=
    (V.snd (N Z) (N Z)).comp (r:=Prod.snd) (V.snd A (grid Z))
  exact ((i.lt (h.up _).left).and (((h.up _).get i).eq j)).congr fun _ => at_prefix.symm

def Act (s : U) (w k : ℕ) := pair (prefixCode w) (nat k) ∈ s

def respond (s : U) (w : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, Act s w k then Nat.find h else 0

theorem respond_eq {s : U} {w k : ℕ} :
    k = respond s w ↔
    (Act s w k ∧ ∀ i, i < k → ¬ Act s w i) ∨
    (k = 0 ∧ ¬∃ i, Act s w i) := by
  classical
  unfold respond
  split
  next h =>
    constructor
    · rintro rfl; exact .inl ⟨Nat.find_spec h,fun i hi => Nat.find_min h hi⟩
    · rintro (⟨hk,hm⟩|⟨_,hh⟩)
      · exact le_antisymm (le_of_not_gt fun hl => hm _ hl (Nat.find_spec h)) (Nat.find_min' h hk)
      · exact (hh h).elim
  next h =>
    exact ⟨fun hk => .inr ⟨hk,h⟩,by rintro (⟨hk,_⟩|⟨hk,_⟩); exact (h ⟨_,hk⟩).elim;exact hk⟩

theorem D.act {s : U} (hs : s ∈ M) (hi : Num A n) (hj : Num A m) :
    D A (fun a => Act s (n a) (m a)) :=
  (hi.header.pairing hj.v).mem (V.const hs)

theorem Num.respond {s : U} (hs : s ∈ M) (hi : Num A n) :
    Num A (fun a => IU823.respond s (n a)) := by
  apply Num.of_def
  let G := A.prod (N Z)
  have j := Num.last A
  have i := hi.up (N Z)
  have a := D.act hs i j
  have b := D.act hs (i.up (N Z)) (Num.last G)
  have h := D.each (N Z) (((Num.last G).lt (j.up _)).imp b.not)
  exact ((a.and h).or ((j.eq (Num.const 0)).and (D.some _ b).not)).congr fun _ => respond_eq.symm

theorem internal_response (Z : TransitiveZF M) {s : U} (hs : s ∈ M) :
    seqCode (respond s) ∈ M :=
  (V.seq (A:=N Z) (x:=fun _ => respond s) (Num.respond hs (Num.last _))).memM 0

def strategyTape (s : Baire) : Tape := fun i => decide (s i.unpair.1 = i.unpair.2)
theorem strategyTape_mem (Z : TransitiveZF M) {s : Baire} (hs : seqCode s ∈ M) :
    IU1082.real (strategyTape s) ∈ M := by
  have hn : Num (N Z) (fun i => i) := V.self _
  have d := ((V.const (A:=N Z) hs).read (x:=fun _ => s) hn.left).eq hn.right
  have e : D (N Z) (fun i => strategyTape s i = true) :=
    d.congr fun i => decide_eq_true_iff.symm
  exact (V.real (A:=N Z) (x:=fun _ => strategyTape s)
    (e.comp (r:=Prod.snd) (V.snd _ _))).memM 0

theorem C.readStrategy {s : δ → Baire} (h : C o (fun a => bit (strategyTape (s a)))) :
    C o s := by
  obtain ⟨c,hc⟩ := h
  refine ⟨.mu (readoutZeroTest c),fun a i => evaluates_mu.mpr ⟨?_,?_⟩⟩
  · have v := evaluates_readoutZeroTest (hc a (Nat.pair i (s a i)))
    simpa [bit,strategyTape] using v
  · intro j hj
    refine ⟨1,Nat.zero_lt_one,?_⟩
    have v := evaluates_readoutZeroTest (hc a (Nat.pair i j))
    simpa [bit,strategyTape,ne_of_gt hj] using v
end IU823
