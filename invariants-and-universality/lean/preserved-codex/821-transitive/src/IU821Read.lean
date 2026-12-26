import IU821Arithmetic
import IU821Certificates

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

/-- Formula for Mathlib's square-shell enumeration of pairs. -/
def shellPair (M a b c : Z) : Prop :=
  (a ∈ b ∧ ∃ t ∈ M, times M b b t ∧ plus M t a c) ∨
  (a ∉ b ∧ ∃ t ∈ M, times M a a t ∧ ∃ u ∈ M, plus M t a u ∧ plus M u b c)

theorem shell_arith (z : ZFModel M) : Arith M (shellPair M) := by
  intro C A B D a b d o
  unfold shellPair
  apply Expresses.disj
  · apply Expresses.conj (a.mem b)
    apply existsIn
    exact (times_arith z b.lift b.lift C.here o.lift).conj
      (plus_arith z C.here a.lift d.lift o.lift)
  · apply Expresses.conj (a.mem b).neg
    apply existsIn
    apply Expresses.conj (times_arith z a.lift a.lift C.here o.lift)
    apply existsIn
    exact (plus_arith z C.here.lift a.lift.lift C.more.here o.lift.lift).conj
      (plus_arith z C.more.here b.lift.lift d.lift.lift o.lift.lift)

theorem shell_iff (z : ZFModel M) (i j : ℕ) {u : Z} (hu : u ∈ M) :
    shellPair M (nat i) (nat j) u ↔ nat (Nat.pair i j) = u := by
  rw [shellPair,nat_nat,Nat.pair]
  split
  · rename_i h
    rw [and_iff_right h,or_iff_left (fun v => v.1 h)]
    constructor
    · rintro ⟨t,ht,p,q⟩
      obtain rfl := (times_iff z _ _ ht).mp p
      exact (plus_iff z _ _ hu).mp q
    · exact fun e => ⟨_,z.nat_mem (j*j),(times_iff z _ _ (z.nat_mem _)).mpr rfl,
        (plus_iff z _ _ hu).mpr e⟩
  · rename_i h
    rw [or_iff_right (fun v => h v.1),and_iff_right h]
    constructor
    · rintro ⟨t,ht,p,v,hv,q,r⟩
      obtain rfl := (times_iff z _ _ ht).mp p
      obtain rfl := (plus_iff z _ _ hv).mp q
      exact (plus_iff z _ _ hu).mp r
    · exact fun e => ⟨_,z.nat_mem (i*i),(times_iff z _ _ (z.nat_mem _)).mpr rfl,
        _,z.nat_mem (i*i+i),(plus_iff z _ _ (z.nat_mem _)).mpr rfl,
        (plus_iff z _ _ hu).mpr e⟩

def Matches (w x : Z) : Prop :=
  ∀ i ∈ numbers, ∀ b ∈ numbers, pair i b ∈ w → (i ∈ x ↔ b = nat 1)

theorem matches_iff (w : Word) (x : Tape) :
    Matches (listCode (w.map Bool.toNat)) (real x) ↔ x ∈ rawCylinder w := by
  rw [rawCylinder_eq,Set.mem_iInter]
  constructor
  · intro h i
    have e : pair (nat i.val) (nat ((w[i.val]).toNat)) ∈ listCode (w.map Bool.toNat) :=
      digit_mem.mpr ⟨by simp,by simp⟩
    have d := h _ (nat_mem_numbers _) _ (nat_mem_numbers _) e
    rw [mem_real,nat_injective.eq_iff] at d
    change x i.val = w[i.val]
    cases h₁ : x i.val <;> cases h₂ : w[i.val] <;> simp_all
  · intro h i hi b hb e
    obtain ⟨n,rfl⟩ := mem_range.mp hi
    obtain ⟨m,rfl⟩ := mem_range.mp hb
    obtain ⟨l,rfl⟩ := digit_mem.mp e
    have ln : n < w.length := by simpa using l
    have d : x n = w[n] := h ⟨n,ln⟩
    rw [mem_real,nat_injective.eq_iff,List.getElem_map,d]
    cases w[n] <;> decide

def OpenAt (M B i x : Z) : Prop := ∃ w ∈ M, pair i w ∈ B ∧ Matches w x

theorem openAt_iff (z : ZFModel M) (B : ℕ → Basis) (i : ℕ) (x : Tape) :
    OpenAt M (opensCode B) (nat i) (real x) ↔ x ∈ basicOpen (B i) := by
  constructor
  · rintro ⟨w,_,e,mat⟩
    obtain ⟨⟨⟨n,p⟩,b⟩,eq⟩ := mem_range.mp e
    change pair (nat n) (listCode (p.map Bool.toNat)) = pair (nat i) w at eq
    obtain ⟨hn,rfl⟩ := pair_injective eq
    obtain rfl := nat_injective hn
    exact ⟨p,b,(matches_iff _ _).mp mat⟩
  · rintro ⟨p,b,r⟩
    exact ⟨_,listCode_mem z (p.map Bool.toNat),mem_range.mpr ⟨⟨(i,p),b⟩,rfl⟩,
      (matches_iff _ _).mpr r⟩

def BitAt (M B n x : Z) : Prop :=
  ∃ j ∈ numbers, ∀ k ∈ numbers, ∃ t ∈ M, shellPair M j k t ∧
    ∃ i ∈ M, shellPair M n t i ∧ OpenAt M B i x

theorem bitAt_iff (z : ZFModel M) (B : ℕ → Basis) (n : ℕ) (x : Tape) :
    BitAt M (opensCode B) (nat n) (real x) ↔
      ∃ j, ∀ k, x ∈ basicOpen (B (bitIndex n j k)) := by
  constructor
  · rintro ⟨j,hj,p⟩
    obtain ⟨a,rfl⟩ := mem_range.mp hj
    refine ⟨a,fun k => ?_⟩
    obtain ⟨t,ht,e,i,hi,d,r⟩ := p _ (nat_mem_numbers k)
    obtain rfl := (shell_iff z _ _ ht).mp e
    obtain rfl := (shell_iff z _ _ hi).mp d
    exact (openAt_iff z _ _ _).mp r
  · rintro ⟨j,p⟩
    refine ⟨_,nat_mem_numbers j,fun k hk => ?_⟩
    obtain ⟨b,rfl⟩ := mem_range.mp hk
    exact ⟨_,z.nat_mem (Nat.pair j b),(shell_iff z _ _ (z.nat_mem _)).mpr rfl,
      _,z.nat_mem (bitIndex n j b),(shell_iff z _ _ (z.nat_mem _)).mpr rfl,
      (openAt_iff z _ _ _).mpr (p b)⟩

theorem openFormula (z : ZFModel M) {C : Context M} {B I X : C.Space → Z}
    (b : C.Reads B) (i : C.Reads I) (x : C.Reads X)
    (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 1)) :
    C.Expresses (fun a => OpenAt M (B a) (I a) (X a)) := by
  unfold OpenAt
  apply existsIn
  apply Expresses.conj ((i.lift.opair C.here z).mem b.lift)
  unfold Matches
  apply ball z N.lift
  apply ball z N.lift.lift
  exact ((C.more.here.lift.opair C.more.more.here z).mem C.here.lift.lift).imp
    ((C.more.here.lift.mem x.lift.lift.lift).iff (C.more.more.here.eq o.lift.lift.lift))

theorem bitFormula (z : ZFModel M) {C : Context M} {B I X : C.Space → Z}
    (b : C.Reads B) (i : C.Reads I) (x : C.Reads X)
    (N : C.Reads (fun _ => numbers)) (o : C.Reads (fun _ => nat 1))
    (e : C.Reads (fun _ => nat 0)) :
    C.Expresses (fun a => BitAt M (B a) (I a) (X a)) := by
  unfold BitAt
  apply bex z N
  apply ball z N.lift
  apply existsIn
  apply Expresses.conj (shell_arith z C.here.lift.lift C.more.here.lift
    C.more.more.here e.lift.lift.lift)
  apply existsIn
  exact (shell_arith z i.lift.lift.lift.lift C.more.more.here.lift
    C.more.more.more.here e.lift.lift.lift.lift).conj
    (openFormula z b.lift.lift.lift.lift C.more.more.more.here x.lift.lift.lift.lift
      N.lift.lift.lift.lift o.lift.lift.lift.lift)


variable {f : Tape → Tape} {B : ℕ → Basis}

/-- No evaluation closure is included in ZFModel. Evaluation is a
particular instance of Separation on the internal natural numbers. -/
theorem value_mem (z : ZFModel M) (hB : opensCode B ∈ M)
    (h : bitWitness (fun i => basicOpen (B i)) f) {x : Tape} (hx : realIn M x) :
    realIn M (f x) := by
  let v := [opensCode B,real x,numbers,nat 1,nat 0]
  have hm : ZFSet.sep (fun n => BitAt M (opensCode B) n (real x)) numbers ∈ M := by
    apply z.separate z.infinity v
    · simp [v,hB,show real x ∈ M from hx,z.infinity,z.nat_mem]
    exact bitFormula z (param (v:=v) hB 0 (by simp [v]) rfl).lift (here _)
      (param (v:=v) (show real x ∈ M from hx) 1 (by simp [v]) rfl).lift
      (param (v:=v) z.infinity 2 (by simp [v]) rfl).lift
      (param (v:=v) (z.nat_mem 1) 3 (by simp [v]) rfl).lift
      (param (v:=v) (z.nat_mem 0) 4 (by simp [v]) rfl).lift
  unfold realIn
  convert hm using 1
  refine ZFSet.ext fun a => ?_
  rw [mem_sep]
  by_cases ha : a ∈ numbers
  · obtain ⟨i,rfl⟩ := mem_range.mp ha
    rw [mem_real,bitAt_iff z,and_iff_right (nat_mem_numbers i)]
    exact h x i
  · exact ⟨fun t => (ha (real_subset _ t)).elim,fun t => (ha t.1).elim⟩

def IsOutput (M b x y : Z) := ∀ n ∈ numbers, n ∈ y ↔ BitAt M b n x

theorem output_iff (z : ZFModel M) (h : bitWitness (fun i => basicOpen (B i)) f)
    (x y : Tape) : IsOutput M (opensCode B) (real x) (real y) ↔ y = f x := by
  constructor
  · intro k
    funext n
    apply Bool.eq_iff_iff.mpr
    rw [← mem_real,k _ (nat_mem_numbers n),bitAt_iff z]
    exact (h x n).symm
  · rintro rfl n hn
    obtain ⟨i,rfl⟩ := mem_range.mp hn
    rw [mem_real,bitAt_iff z]
    exact h x i

theorem graph_mem (z : ZFModel M) (hB : opensCode B ∈ M)
    (h : bitWitness (fun i => basicOpen (B i)) f) : selectorGraph M f ∈ M := by
  let T := ipow M numbers
  have ht : T ∈ M := z.ipow_mem z.infinity
  let v := [T,opensCode B,numbers,nat 1,nat 0]
  let Q := fun a => ∃ x ∈ T, ∃ y ∈ T, a = pair x y ∧ IsOutput M (opensCode B) x y
  have hm : ZFSet.sep Q (prod T T) ∈ M := by
    apply z.separate (z.ground.prod ht ht) v (by simp [v,ht,hB,z.infinity,z.nat_mem]) Q
    let C := root M v
    have t := param (v:=v) ht 0 (by simp [v]) rfl
    have b := param (v:=v) hB 1 (by simp [v]) rfl
    have n := param (v:=v) z.infinity 2 (by simp [v]) rfl
    have o := param (v:=v) (z.nat_mem 1) 3 (by simp [v]) rfl
    have e := param (v:=v) (z.nat_mem 0) 4 (by simp [v]) rfl
    unfold Q
    apply bex z t.lift
    apply bex z t.lift.lift
    apply Expresses.conj (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z))
    unfold IsOutput
    apply ball z n.lift.lift.lift
    exact (C.more.more.more.here.mem C.more.more.here.lift).iff
      (bitFormula z b.lift.lift.lift.lift C.more.more.more.here C.more.here.lift.lift
        n.lift.lift.lift.lift o.lift.lift.lift.lift e.lift.lift.lift.lift)
  suffices selectorGraph M f = ZFSet.sep Q (prod T T) by rwa [this]
  refine ZFSet.ext fun a => ?_
  rw [selectorGraph,mem_range,mem_sep]
  constructor
  · rintro ⟨⟨x,hx⟩,rfl⟩
    have tx : real x ∈ T := mem_tapes.mpr ⟨x,hx,rfl⟩
    have ty : real (f x) ∈ T := mem_tapes.mpr ⟨_,value_mem z hB h hx,rfl⟩
    exact ⟨pair_mem_prod.mpr ⟨tx,ty⟩,_,tx,_,ty,rfl,(output_iff z h _ _).mpr rfl⟩
  · rintro ⟨_,a,ha,b,hb,rfl,s⟩
    obtain ⟨x,hx,rfl⟩ := mem_tapes.mp ha
    obtain ⟨y,_,rfl⟩ := mem_tapes.mp hb
    obtain rfl := (output_iff z h _ _).mp s
    exact ⟨⟨x,hx⟩,rfl⟩

theorem coded_of_bits (z : ZFModel M) {U : ℕ → Set Tape}
    (u : openSequence M U) (h : bitWitness U f) : codedSelector M f := by
  refine ⟨h.measurable u,?_,?_,U,u,h⟩
  · obtain ⟨b,hb,rfl⟩ := (show ∃ b, opensCode b ∈ M ∧ U = fun i => basicOpen (b i) from by
      obtain ⟨b,hb,e⟩ := u
      exact ⟨b,hb,funext e⟩)
    exact fun _ hx => value_mem z hb h hx
  · obtain ⟨b,hb,e⟩ := u
    have eq : U = fun i => basicOpen (b i) := funext e
    rw [eq] at h
    exact graph_mem z hb h

end IU821Internal
