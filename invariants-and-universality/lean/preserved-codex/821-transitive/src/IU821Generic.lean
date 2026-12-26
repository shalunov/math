import IU821Words

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.LocalSelection InvariantsUniversality.Chapter4.Eggleston
open Context
variable {M : Z}

/-! An arbitrary nonempty internally coded countable intersection of
opens has a point in the model. The second coordinate of move i gives
a deadline by which an open witness for requirement i must fit. -/

def High (M k : Z) : Prop := ∃ d ∈ numbers, shellPair M (nat 1) d k

theorem high_iff (z : ZFModel M) (k : ℕ) : High M (nat k) ↔ k.unpair.1 = 1 := by
  constructor
  · rintro ⟨d,hd,a⟩
    obtain ⟨n,rfl⟩ := mem_range.mp hd
    obtain rfl := nat_injective ((shell_iff z _ _ (z.nat_mem _)).mp a)
    rw [Nat.unpair_pair]
  · intro e
    refine ⟨_,nat_mem_numbers k.unpair.2,(shell_iff z _ _ (z.nat_mem _)).mpr ?_⟩
    rw [← e,Nat.pair_unpair]

theorem highFormula (z : ZFModel M) {C : Context M} {K : C.Space → Z}
    (k : C.Reads K) (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 0))
    (u : C.Reads (fun _ => nat 1)) : C.Expresses (fun a => High M (K a)) := by
  unfold High
  apply bex z N
  exact shell_arith z u.lift C.here k.lift o.lift

def readTape (p : ℕ → ℕ) : Tape := fun n => (p n).unpair.1 == 1

theorem readTape_mem (z : ZFModel M) {p : ℕ → ℕ} (hp : playIn M p) :
    realIn M (readTape p) := by
  let v := [playCode p,numbers,nat 0,nat 1]
  let P := fun j => ∃ k ∈ numbers, pair j k ∈ playCode p ∧ High M k
  have hm : ZFSet.sep P numbers ∈ M := by
    apply z.separate z.infinity v
      (by simp [v,z.infinity,z.nat_mem,show playCode p ∈ M from hp])
    let C := root M v
    have t := param (v:=v) (show playCode p ∈ M from hp) 0 (by simp [v]) rfl
    have N := param (v:=v) z.infinity 1 (by simp [v]) rfl
    have o := param (v:=v) (z.nat_mem 0) 2 (by simp [v]) rfl
    have u := param (v:=v) (z.nat_mem 1) 3 (by simp [v]) rfl
    unfold P
    apply bex z N.lift
    exact ((C.here.lift.opair C.more.here z).mem t.lift.lift).conj
      (highFormula z C.more.here N.lift.lift o.lift.lift u.lift.lift)
  unfold realIn
  convert hm using 1
  apply ZFSet.ext
  intro w
  rw [mem_sep]
  by_cases h : w ∈ numbers
  · rw [and_iff_right h]
    obtain ⟨n,rfl⟩ := mem_range.mp h
    rw [mem_real,readTape,beq_iff_eq,← high_iff z]
    constructor
    · exact fun a => ⟨_,nat_mem_numbers _,(mem_graph _ n _).mpr rfl,a⟩
    · rintro ⟨k,_,e,a⟩
      obtain rfl := (mem_graph _ n _).mp e
      exact a
  · exact ⟨fun a => (h (real_subset _ a)).elim,fun a => (h a.1).elim⟩

def Fits (M t w d : Z) :=
  ∀ j ∈ numbers, ∀ b ∈ numbers, pair j b ∈ w →
    j ∈ d ∧ ∀ k ∈ numbers, pair j k ∈ t → (High M k ↔ b = nat 1)

def CheckOpen (M B t : Z) :=
  ∀ i ∈ numbers, ∀ k ∈ numbers, pair i k ∈ t →
    ∃ a ∈ numbers, ∃ d ∈ numbers, shellPair M a d k ∧
      ∃ w ∈ M, pair i w ∈ B ∧ Fits M t w d

theorem check_mono (B : Z) (t u : Z) (sub : t ⊆ u) (h : CheckOpen M B u) :
    CheckOpen M B t := by
  intro i hi k hk r
  obtain ⟨a,ha,d,hd,v,w,hw,e,f⟩ := h i hi k hk (sub r)
  refine ⟨a,ha,d,hd,v,w,hw,e,fun j hj b hb l => ?_⟩
  obtain ⟨m,q⟩ := f _ hj _ hb l
  exact ⟨m,fun _ hc c => q _ hc (sub c)⟩

theorem fitsFormula (z : ZFModel M) {C : Context M} {T W D : C.Space → Z}
    (t : C.Reads T) (w : C.Reads W) (d : C.Reads D) (N : C.Reads (fun _ => numbers))
    (o : C.Reads (fun _ => nat 0)) (u : C.Reads (fun _ => nat 1)) :
    C.Expresses (fun a => Fits M (T a) (W a) (D a)) := by
  unfold Fits
  apply ball z N
  apply ball z N.lift
  apply Expresses.imp ((C.here.lift.opair C.more.here z).mem w.lift.lift)
  apply Expresses.conj (C.here.lift.mem d.lift.lift)
  apply ball z N.lift.lift
  exact ((C.here.lift.lift.opair C.more.more.here z).mem t.lift.lift.lift).imp
    ((highFormula z C.more.more.here N.lift.lift.lift o.lift.lift.lift u.lift.lift.lift).iff
    (C.more.here.lift.eq u.lift.lift.lift))

theorem checkFormula (z : ZFModel M) {C : Context M} {B T : C.Space → Z}
    (b : C.Reads B) (t : C.Reads T) (N : C.Reads (fun _ => numbers))
    (o : C.Reads (fun _ => nat 0)) (u : C.Reads (fun _ => nat 1)) :
    C.Expresses (fun a => CheckOpen M (B a) (T a)) := by
  unfold CheckOpen
  apply ball z N
  apply ball z N.lift
  apply Expresses.imp ((C.here.lift.opair C.more.here z).mem t.lift.lift)
  apply bex z N.lift.lift
  apply bex z N.lift.lift.lift
  apply Expresses.conj (shell_arith z C.more.more.here.lift C.more.more.more.here
    C.more.here.lift.lift o.lift.lift.lift.lift)
  apply existsIn
  exact ((C.here.lift.lift.lift.lift.opair C.more.more.more.more.here z).mem
    b.lift.lift.lift.lift.lift).conj
    (fitsFormula z t.lift.lift.lift.lift.lift C.more.more.more.more.here
      C.more.more.more.here.lift N.lift.lift.lift.lift.lift
      o.lift.lift.lift.lift.lift u.lift.lift.lift.lift.lift)


theorem fits_mono {w d t u : Z} (sub : t ⊆ u) (h : Fits M u w d) : Fits M t w d := by
  intro j hj b hb r
  obtain ⟨l,q⟩ := h j hj b hb r
  exact ⟨l,fun k hk a => q k hk (sub a)⟩

theorem fits_encode (z : ZFModel M) {x : Tape} {w : Word} (h : x ∈ rawCylinder w)
    (d : ℕ → ℕ) (n : ℕ) :
    Fits M (listCode (before (fun j => Nat.pair (x j).toNat (d j)) n))
      (listCode (w.map Bool.toNat)) (nat w.length) := by
  intro j hj b hb r
  obtain ⟨i,rfl⟩ := mem_range.mp hj
  have e := (matches_iff w x).mpr h _ (nat_mem_numbers _) b hb r
  rw [mem_real] at e
  obtain ⟨v,rfl⟩ := mem_range.mp hb
  refine ⟨nat_nat.mpr (by simpa using (digit_mem.mp r).choose),?_⟩
  intro k hk a
  obtain ⟨m,rfl⟩ := mem_range.mp hk
  rw [high_iff z,← (before_digit.mp a).2,Nat.unpair_pair,← e]
  cases x i <;> simp

theorem fits_decode (z : ZFModel M) {w : Z} {p : ℕ → ℕ} {d n : ℕ} (le : d ≤ n)
    (h : Fits M (listCode (before p n)) w (nat d)) : Matches w (real (readTape p)) := by
  intro j hj b hb r
  obtain ⟨i,rfl⟩ := mem_range.mp hj
  obtain ⟨l,q⟩ := h _ (nat_mem_numbers i) _ hb r
  have e := q _ (nat_mem_numbers (p i)) (before_digit.mpr ⟨(nat_nat.mp l).trans_le le,rfl⟩)
  rw [high_iff z] at e
  rwa [mem_real,readTape,beq_iff_eq]

theorem meets_requirements (z : ZFModel M) {B : ℕ → Basis} {p : ℕ → ℕ}
    (h : ∀ n, CheckOpen M (opensCode B) (listCode (before p n))) (i : ℕ) :
    readTape p ∈ basicOpen (B i) := by
  let n := max (i+1) (p i).unpair.2
  obtain ⟨a,ha,d,hd,r,w,hw,e,t⟩ := h n _ (nat_mem_numbers i) _ (nat_mem_numbers (p i))
    (before_digit.mpr ⟨Nat.lt_succ_self i |>.trans_le (le_max_left _ _),rfl⟩)
  obtain ⟨a,rfl⟩ := mem_range.mp ha
  obtain ⟨d,rfl⟩ := mem_range.mp hd
  have eq := nat_injective ((shell_iff z _ _ (z.nat_mem _)).mp r)
  have le : d ≤ n := by simp [n,← eq]
  exact (openAt_iff z B i _).mp ⟨w,hw,e,fits_decode z le t⟩

theorem reflect_open_in_cylinder (z : ZFModel M) {U : ℕ → Set Tape} (hU : openSequence M U)
    {u : Word} {x : Tape} (hx : x ∈ rawCylinder u) (h : ∀ n, x ∈ U n) :
    ∃ y, realIn M y ∧ y ∈ rawCylinder u ∧ ∀ n, y ∈ U n := by
  obtain ⟨B,hB,eq⟩ := hU
  have ex (i : ℕ) : ∃ w, B i w ∧ x ∈ rawCylinder w := by
    have a := h i
    rw [eq] at a
    exact a
  choose w hw hit using ex
  let d := fun j => (w j).length
  let p := fun j => Nat.pair (x j).toNat (d j)
  let W := listCode (u.map Bool.toNat)
  let v := [opensCode B,numbers,nat 0,nat 1,W,nat u.length]
  have hW : W ∈ M := listCode_mem z _
  have hv : ∀ a ∈ v, a ∈ M := by simp [v,hB,z.infinity,z.nat_mem,hW]
  let P := fun t => CheckOpen M (opensCode B) t ∧ Fits M t W (nat u.length)
  have f : (root M v).more.Expresses (fun a => P a.1.val) := by
    let C := root M v
    have b := param (v:=v) hB 0 (by simp [v]) rfl
    have N := param (v:=v) z.infinity 1 (by simp [v]) rfl
    have o := param (v:=v) (z.nat_mem 0) 2 (by simp [v]) rfl
    have a := param (v:=v) (z.nat_mem 1) 3 (by simp [v]) rfl
    have t := param (v:=v) hW 4 (by simp [v]) rfl
    have l := param (v:=v) (z.nat_mem u.length) 5 (by simp [v]) rfl
    exact (checkFormula z b.lift C.here N.lift o.lift a.lift).conj
      (fitsFormula z C.here t.lift l.lift N.lift o.lift a.lift)
  have path (n : ℕ) : P (listCode (before p n)) := by
    refine ⟨?_,fits_encode z hx d n⟩
    intro i hi k hk r
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain ⟨k,rfl⟩ := mem_range.mp hk
    exact ⟨_,nat_mem_numbers (x i).toNat,_,nat_mem_numbers (d i),
      (shell_iff z _ _ (z.nat_mem _)).mpr (congrArg nat (before_digit.mp r).2),
      _,listCode_mem z ((w i).map Bool.toNat),
      mem_range.mpr ⟨⟨(i,w i),hw i⟩,rfl⟩,fits_encode z (hit i) d n⟩
  obtain ⟨q,hq,c⟩ := reflect_history z v hv P f
    (fun _ _ sub t => ⟨check_mono _ _ _ sub t.1,fits_mono sub t.2⟩) path
  refine ⟨_,readTape_mem z hq,(matches_iff _ _).mp (fits_decode z le_rfl (c u.length).2),?_⟩
  intro i
  rw [eq]
  exact meets_requirements z (fun j => (c j).1) i

theorem internal_generic (z : ZFModel M) {D : ℕ → Set Tape} (hd : openSequence M D)
    (dens : ∀ n, Dense (D n)) (u : Word) :
    ∃ y, realIn M y ∧ y ∈ rawCylinder u ∧ ∀ n, y ∈ D n := by
  have op (n : ℕ) : IsOpen (D n) := by
    obtain ⟨B,_,e⟩ := hd
    rw [e]; exact basis_open _
  obtain ⟨x,hx,c⟩ := (dense_iInter_of_isOpen op dens).inter_open_nonempty _
    (rawCylinder_open' u) (rawCylinders_nonempty u)
  exact reflect_open_in_cylinder z hd hx (Set.mem_iInter.mp c)

end IU821Internal

