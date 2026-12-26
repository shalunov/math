import IU821Binary

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston InvariantsUniversality.Chapter8.LocalSelection
open Context
variable {M : Z}

/-- A single uniform sequence of open codes. For category, use a
relative open bit and the dense domains. For measure, use an open bit
on the first available closed piece, checking all earlier exclusions. -/
def Row (M A B : Z) (cat : Bool) (n j k w : Z) : Prop :=
  (k = nat 0 ∧ (if cat then pair n w ∈ A else
    ∃ r ∈ M, shellPair M n j r ∧ pair r w ∈ A)) ∨
  (∃ d ∈ numbers, suc M d k ∧ (if cat then pair d w ∈ B else
    (d ∈ j ∧ pair d w ∈ B) ∨ (d ∉ j ∧ Escape M B j d w)))

def Mix (M A B : Z) (cat : Bool) (i w : Z) :=
  ∃ n ∈ numbers, ∃ t ∈ numbers, shellPair M n t i ∧
  ∃ j ∈ numbers, ∃ k ∈ numbers, shellPair M j k t ∧ Row M A B cat n j k w

def mixed (M A B : Z) (cat : Bool) (i : ℕ) : Basis :=
  fun w => Mix M A B cat (nat i) (wordCode w)

theorem rowFormula (z : ZFModel M) {C : Context M} {A B E J K W : C.Space → Z}
    (a : C.Reads A) (b : C.Reads B) (cat : Bool) (n : C.Reads E)
    (j : C.Reads J) (k : C.Reads K) (w : C.Reads W)
    (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 0)) :
    C.Expresses (fun t => Row M (A t) (B t) cat (E t) (J t) (K t) (W t)) := by
  unfold Row
  apply Expresses.disj
  · apply Expresses.conj (k.eq o)
    cases cat
    · simp only [Bool.false_eq_true,↓reduceIte]
      apply existsIn
      exact (shell_arith z n.lift j.lift C.here o.lift).conj ((C.here.opair w.lift z).mem a.lift)
    · exact (n.opair w z).mem a
  apply bex z N
  apply Expresses.conj (succFormula C.here k.lift)
  cases cat
  · exact ((C.here.mem j.lift).conj ((C.here.opair w.lift z).mem b.lift)).disj
      ((C.here.mem j.lift).neg.conj (escapeFormula z b.lift j.lift C.here w.lift N.lift))
  · exact (C.here.opair w.lift z).mem b.lift

theorem mixFormula (z : ZFModel M) {C : Context M} {A B I W : C.Space → Z}
    (a : C.Reads A) (b : C.Reads B) (cat : Bool) (i : C.Reads I)
    (w : C.Reads W) (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 0)) :
    C.Expresses (fun t => Mix M (A t) (B t) cat (I t) (W t)) := by
  unfold Mix
  apply bex z N
  apply bex z N.lift
  apply Expresses.conj (shell_arith z C.here.lift C.more.here i.lift.lift o.lift.lift)
  apply bex z N.lift.lift
  apply bex z N.lift.lift.lift
  exact (shell_arith z C.more.more.here.lift C.more.more.more.here C.more.here.lift.lift
    o.lift.lift.lift.lift).conj
    (rowFormula z a.lift.lift.lift.lift b.lift.lift.lift.lift cat C.here.lift.lift.lift
      C.more.more.here.lift C.more.more.more.here w.lift.lift.lift.lift N.lift.lift.lift.lift
      o.lift.lift.lift.lift)

theorem mixed_mem (z : ZFModel M) {A B : Z} (ha : A ∈ M) (hb : B ∈ M) (cat : Bool) :
    opensCode (mixed M A B cat) ∈ M := by
  let v := [A,B,numbers,nat 0,binary]
  let P := fun t => ∃ i ∈ numbers, ∃ w ∈ binary, t = pair i w ∧ Mix M A B cat i w
  have hm : ZFSet.sep P (prod numbers binary) ∈ M := by
    apply z.separate (z.ground.prod z.infinity (binary_mem z)) v
      (by simp [v,ha,hb,z.infinity,z.nat_mem,binary_mem z])
    let C := root M v
    have a := param (v:=v) ha 0 (by simp [v]) rfl
    have b := param (v:=v) hb 1 (by simp [v]) rfl
    have N := param (v:=v) z.infinity 2 (by simp [v]) rfl
    have o := param (v:=v) (z.nat_mem 0) 3 (by simp [v]) rfl
    have W := param (v:=v) (binary_mem z) 4 (by simp [v]) rfl
    unfold P
    apply bex z N.lift
    apply bex z W.lift.lift
    exact (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z)).conj
      (mixFormula z a.lift.lift.lift b.lift.lift.lift cat C.more.here.lift C.more.more.here
        N.lift.lift.lift o.lift.lift.lift)
  convert hm using 1
  apply ZFSet.ext
  intro t
  rw [mem_sep]
  constructor
  · intro h
    obtain ⟨⟨⟨i,w⟩,p⟩,rfl⟩ := mem_range.mp h
    have hw : wordCode w ∈ binary := mem_range.mpr ⟨w,rfl⟩
    exact ⟨pair_mem_prod.mpr ⟨nat_mem_numbers i,hw⟩,_,nat_mem_numbers _,_,hw,rfl,p⟩
  · rintro ⟨_,i,hi,w,hw,rfl,h⟩
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain ⟨w,rfl⟩ := mem_range.mp hw
    exact opens_entry.mpr h

theorem mixed_at (z : ZFModel M) (A B : Z) (cat : Bool) (n j k : ℕ) (w : Word) :
    mixed M A B cat (bitIndex n j k) w ↔
      Row M A B cat (nat n) (nat j) (nat k) (wordCode w) := by
  constructor
  · rintro ⟨a,ha,t,ht,r,b,hb,c,hc,e,u⟩
    obtain ⟨a,rfl⟩ := mem_range.mp ha
    obtain ⟨t,rfl⟩ := mem_range.mp ht
    obtain ⟨b,rfl⟩ := mem_range.mp hb
    obtain ⟨c,rfl⟩ := mem_range.mp hc
    have e₁ := congrArg Nat.unpair (nat_injective ((shell_iff z _ _ (z.nat_mem _)).mp r))
    rw [bitIndex,Nat.unpair_pair,Nat.unpair_pair,Prod.mk.injEq] at e₁
    obtain ⟨rfl,rfl⟩ := e₁
    have e₂ := congrArg Nat.unpair (nat_injective ((shell_iff z _ _ (z.nat_mem _)).mp e))
    rw [Nat.unpair_pair,Nat.unpair_pair,Prod.mk.injEq] at e₂
    obtain ⟨rfl,rfl⟩ := e₂
    exact u
  · exact fun h => ⟨_,nat_mem_numbers n,_,nat_mem_numbers (Nat.pair j k),
      (shell_iff z _ _ (z.nat_mem _)).mpr rfl,_,nat_mem_numbers j,_,nat_mem_numbers k,
      (shell_iff z _ _ (z.nat_mem _)).mpr rfl,h⟩


def rows (M : Z) (A B : ℕ → Basis) (cat : Bool) (i : ℕ) :=
  basicOpen (mixed M (opensCode A) (opensCode B) cat i)

theorem row_zero (z : ZFModel M) (A B : ℕ → Basis) (cat : Bool) (n j : ℕ) :
    rows M A B cat (bitIndex n j 0) = basicOpen (A (if cat then n else Nat.pair n j)) := by
  unfold rows
  apply congrArg basicOpen
  funext w
  apply propext
  rw [mixed_at z,Row,or_iff_left]
  · rw [and_iff_right rfl]
    cases cat
    · simp only [Bool.false_eq_true,↓reduceIte]
      constructor
      · rintro ⟨r,hr,p,h⟩
        obtain rfl := (shell_iff z _ _ hr).mp p
        exact opens_entry.mp h
      · intro b
        exact ⟨_,z.nat_mem (Nat.pair n j),(shell_iff z _ _ (z.nat_mem _)).mpr rfl,opens_entry.mpr b⟩
    · exact opens_entry
  · rintro ⟨d,hd,h,_⟩
    obtain ⟨k,rfl⟩ := mem_range.mp hd
    rw [suc_iff z (z.nat_mem _) (z.nat_mem _),← nat_suc,nat_injective.eq_iff] at h
    omega

theorem row_next (z : ZFModel M) (A B : ℕ → Basis) (cat : Bool) (n j k : ℕ) :
    rows M A B cat (bitIndex n j (k+1)) =
      if cat then basicOpen (B k)
      else if k < j then basicOpen (B k) else basicOpen (escapeOpen M B j k) := by
  have aux (w : Word) : mixed M (opensCode A) (opensCode B) cat (bitIndex n j (k+1)) w ↔
      if cat then B k w else if k < j then B k w else escapeOpen M B j k w := by
    rw [mixed_at z,Row,or_iff_right (fun h => (Nat.succ_ne_zero _) (nat_injective h.1))]
    have p : suc M (nat k) (nat (k+1)) :=
      (suc_iff z (z.nat_mem _) (z.nat_mem _)).mpr (nat_suc _)
    constructor
    · rintro ⟨d,hd,e,h⟩
      obtain ⟨d,rfl⟩ := mem_range.mp hd
      rw [suc_iff z (z.nat_mem _) (z.nat_mem _),← nat_suc,nat_injective.eq_iff,
        Nat.succ.injEq] at e
      subst d
      cases cat <;> by_cases l : k < j <;> simp_all [nat_nat,opens_entry,escapeOpen]
    · intro h
      refine ⟨_,nat_mem_numbers k,p,?_⟩
      cases cat <;> by_cases l : k < j <;> simp_all [nat_nat,opens_entry,escapeOpen]
  unfold rows
  cases cat <;> by_cases l : k < j <;> simp [basicOpen,aux,l] at *

end IU821Internal

