import IU821Rank

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z}

/-! Absoluteness of branch existence for trees of graph-coded words.
Choosing the minimum attainable digit uses only Separation in the model. -/

def extRel (X : Z) : Z :=
  ZFSet.sep (fun w => ∃ u ∈ X, ∃ v ∈ X,
    w = pair u v ∧ v ⊆ u ∧ ¬ u ⊆ v) (prod X X)

theorem extRel_mem {X : Z} (z : ZFModel M) (hx : X ∈ M) : extRel X ∈ M := by
  apply z.separate (z.ground.prod hx hx) [X] (by simp [hx])
  let C := root M [X]
  have e := param (v:=[X]) hx 0 (by simp) rfl
  apply bex z e.lift
  apply bex z e.lift.lift
  exact (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z)).conj
    ((C.more.more.here.subset C.more.here.lift z).conj
      (C.more.here.lift.subset C.more.more.here z).neg)

theorem mem_extRel {X u v : Z} (hu : u ∈ X) (hv : v ∈ X) :
    pair u v ∈ extRel X ↔ v ⊆ u ∧ ¬ u ⊆ v := by
  rw [extRel,mem_sep]
  constructor
  · rintro ⟨_,a,_,b,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    exact h
  · exact fun h => ⟨pair_mem_prod.mpr ⟨hu,hv⟩,u,hu,v,hv,rfl,h⟩

theorem transExtRel (X : Z) : TransOn X (extRel X) := by
  intro a ha b hb c hc ab bc
  obtain ⟨e,f⟩ := (mem_extRel ha hb).mp ab
  obtain ⟨g,_⟩ := (mem_extRel hb hc).mp bc
  exact (mem_extRel ha hc).mpr ⟨fun _ h => e (g h),fun h => f (fun _ t => g (h t))⟩

theorem digit_mem {w : List ℕ} {n k : ℕ} :
    pair (nat n) (nat k) ∈ listCode w ↔ ∃ h : n < w.length, w[n] = k := by
  rw [listCode,mem_range]
  constructor
  · rintro ⟨⟨i,hi⟩,e⟩
    obtain ⟨a,b⟩ := pair_injective e
    change nat i = nat n at a
    obtain rfl := nat_injective a
    exact ⟨hi,nat_injective b⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨n,h⟩,congrArg (fun v => pair (nat n) (nat v)) e⟩

theorem before_digit {p : ℕ → ℕ} {m n k : ℕ} :
    pair (nat n) (nat k) ∈ listCode (before p m) ↔ n < m ∧ p n = k := by
  simp [digit_mem,before]

theorem before_mono {p : ℕ → ℕ} {m n : ℕ} (mn : m ≤ n) :
    listCode (before p m) ⊆ listCode (before p n) := by
  intro x hx
  obtain ⟨i,rfl⟩ := mem_range.mp hx
  apply before_digit.mpr
  have hi : i.val < m := by simpa [before] using i.isLt
  have e : pair (nat i.val) (nat ((before p m).get i)) ∈ listCode (before p m) := by
    rw [listCode,mem_range]
    exact ⟨i,rfl⟩
  exact ⟨hi.trans_le mn,(before_digit.mp e).2⟩

theorem badNodes (z : ZFModel M) {X : Z} (hX : X ∈ M) {p : ℕ → ℕ}
    (hp : ∀ n, listCode (before p n) ∈ X) :
    ∃ B ∈ M, B ⊆ X ∧ (∃ t, t ∈ B) ∧
      ∀ t ∈ B, ∃ u ∈ B, t ⊆ u ∧ ¬ u ⊆ t := by
  classical
  have h : ¬InternalWF M X (extRel X) := fun wf =>
    externalDescentImpossible z hX (extRel_mem z hX) (transExtRel X) wf _ hp (fun n =>
      (mem_extRel (hp (n+1)) (hp n)).mpr
        ⟨before_mono n.le_succ,fun back =>
          (Nat.lt_irrefl n) (before_digit.mp
            (back (before_digit.mpr ⟨n.lt_succ_self,show p n = p n from rfl⟩))).1⟩)
  unfold InternalWF at h
  push Not at h
  obtain ⟨B,hB,s,ne,more⟩ := h
  refine ⟨B,hB,s,ne,fun t ht => ?_⟩
  obtain ⟨u,hu,e⟩ := more t ht
  exact ⟨u,hu,(mem_extRel (s hu) (s ht)).mp e⟩

def Agree (t u j : Z) : Prop :=
  ∀ i ∈ numbers, i ∈ j → ∀ a ∈ numbers, pair i a ∈ t → pair i a ∈ u

def LeastAt (B t j : Z) : Prop :=
  ∀ a ∈ numbers, pair j a ∈ t → ∀ u ∈ B, Agree t u j →
    ∀ b ∈ numbers, pair j b ∈ u → b ∉ a

def Good (B t n : Z) : Prop :=
  ∀ j ∈ numbers, j ∈ n ∨ j = n → LeastAt B t j

def WinDigit (B n a : Z) : Prop :=
  ∃ t ∈ B, pair n a ∈ t ∧ Good B t n

theorem agreeFormula (z : ZFModel M) {C : Context M}
    {T U J N : C.Space → Z} (t : C.Reads T) (u : C.Reads U) (j : C.Reads J)
    (n : C.Reads N) (eq : ∀ i, N i = numbers) :
    C.Expresses (fun i => Agree (T i) (U i) (J i)) := by
  have h : N = fun _ => numbers := funext eq
  rw [h] at n
  unfold Agree
  apply ball z n
  apply Expresses.imp (C.here.mem j.lift)
  apply ball z n.lift
  have e := C.here.lift.opair C.more.here z
  exact (e.mem t.lift.lift).imp (e.mem u.lift.lift)

theorem leastFormula (z : ZFModel M) {C : Context M}
    {B T J : C.Space → Z} (b : C.Reads B) (t : C.Reads T) (j : C.Reads J)
    (n : C.Reads (fun _ => numbers)) :
    C.Expresses (fun i => LeastAt (B i) (T i) (J i)) := by
  unfold LeastAt
  apply ball z n
  apply Expresses.imp ((j.lift.opair C.here z).mem t.lift)
  apply ball z b.lift
  apply Expresses.imp (agreeFormula z t.lift.lift C.more.here j.lift.lift n.lift.lift (fun _ => rfl))
  apply ball z n.lift.lift
  exact ((j.lift.lift.lift.opair C.more.more.here z).mem C.more.here.lift).imp
    (C.more.more.here.mem C.here.lift.lift).neg

theorem winFormula (z : ZFModel M) {C : Context M}
    {B I A : C.Space → Z} (b : C.Reads B) (i : C.Reads I) (a : C.Reads A)
    (n : C.Reads (fun _ => numbers)) :
    C.Expresses (fun s => WinDigit (B s) (I s) (A s)) := by
  unfold WinDigit
  apply bex z b
  apply Expresses.conj ((i.lift.opair a.lift z).mem C.here)
  unfold Good
  apply ball z n.lift
  exact ((C.more.here.mem i.lift.lift).disj (C.more.here.eq i.lift.lift)).imp
    (leastFormula z b.lift.lift C.here.lift C.more.here n.lift.lift)

theorem digitSet_mem (z : ZFModel M) {B : Z} (hb : B ∈ M) :
    ZFSet.sep (fun p => ∃ i ∈ numbers, ∃ a ∈ numbers,
      p = pair i a ∧ WinDigit B i a) (prod numbers numbers) ∈ M := by
  apply z.separate (z.ground.prod z.infinity z.infinity) [B,numbers] (by simp [hb,z.infinity])
  let C := root M [B,numbers]
  have n := param (v:=[B,numbers]) z.infinity 1 (by simp) rfl
  have b := param (v:=[B,numbers]) hb 0 (by simp) rfl
  apply bex z n.lift
  apply bex z n.lift.lift
  exact (C.here.lift.lift.eq (C.more.here.lift.opair C.more.more.here z)).conj
    (winFormula z b.lift.lift.lift C.more.here.lift C.more.more.here n.lift.lift.lift)


theorem nat_nat {i j : ℕ} : nat i ∈ nat j ↔ i < j := by
  rw [nat,nat,Ordinal.toZFSet_mem_toZFSet_iff]
  simp

def Words (B : Z) := ∀ t ∈ B, ∃ w, t = listCode w
def digit (t : Z) (i a : ℕ) := pair (nat i) (nat a) ∈ t
def Long (t : Z) (n : ℕ) := ∀ i < n, ∃ a, digit t i a
def Initial (t u : Z) (n : ℕ) := ∀ i < n, ∀ a, digit t i a → digit u i a
def Best (B t : Z) (n : ℕ) := ∀ j < n, LeastAt B t (nat j)

theorem digit_unique {t : Z} (ht : ∃ w, t = listCode w)
    {i a b} (ha : digit t i a) (hb : digit t i b) : a = b := by
  obtain ⟨w,rfl⟩ := ht
  obtain ⟨_,e⟩ := digit_mem.mp ha
  obtain ⟨_,f⟩ := digit_mem.mp hb
  exact e.symm.trans f

theorem initial_iff {t u : Z} {n : ℕ} : Agree t u (nat n) ↔ Initial t u n := by
  constructor
  · exact fun h i hi a => h _ (nat_mem_numbers i) (nat_nat.mpr hi) _ (nat_mem_numbers a)
  · intro h i hi li a ha
    obtain ⟨k,rfl⟩ := mem_range.mp hi
    obtain ⟨b,rfl⟩ := mem_range.mp ha
    exact h k (nat_nat.mp li) b

theorem good_iff {B t : Z} {n : ℕ} : Good B t (nat n) ↔ Best B t (n+1) := by
  constructor
  · intro h j hj
    exact h _ (nat_mem_numbers j) ((Nat.lt_succ_iff_lt_or_eq.mp hj).imp
      nat_nat.mpr (congrArg nat))
  · intro h j hj k
    obtain ⟨i,rfl⟩ := mem_range.mp hj
    exact h i (Nat.lt_succ_iff_lt_or_eq.mpr (k.imp nat_nat.mp (fun e => nat_injective e)))

theorem long_of_digit {t : Z} (ht : ∃ w, t = listCode w) {n a} (h : digit t n a) :
    Long t (n+1) := by
  obtain ⟨w,rfl⟩ := ht
  obtain ⟨hn,_⟩ := digit_mem.mp h
  intro j hj
  have hi := hj.trans_le hn
  exact ⟨w[j],digit_mem.mpr ⟨hi,rfl⟩⟩

theorem extend_digit {t u : Z} (ht : ∃ w, t = listCode w)
    (hu : ∃ w, u = listCode w) (sub : t ⊆ u) (strict : ¬ u ⊆ t)
    {n} (len : Long t n) : ∃ a, digit u n a := by
  obtain ⟨w,rfl⟩ := ht
  obtain ⟨v,rfl⟩ := hu
  have hn : n ≤ w.length := by
    by_contra! h
    obtain ⟨a,ha⟩ := len _ h
    exact (Nat.lt_irrefl _) (digit_mem.mp ha).choose
  have hlt : w.length < v.length := by
    by_contra! h
    apply strict
    intro x hx
    obtain ⟨i,rfl⟩ := mem_range.mp hx
    have hi : i.val < w.length := i.isLt.trans_le h
    have e := digit_mem.mp (sub (digit_mem.mpr ⟨hi,show w[i.val] = w[i.val] from rfl⟩))
    exact digit_mem.mpr ⟨hi,e.choose_spec.symm⟩
  have hv := hn.trans_lt hlt
  exact ⟨v[n],digit_mem.mpr ⟨hv,rfl⟩⟩

theorem best_extend {B t u : Z} {n : ℕ} (ht : Long t n) (bt : Best B t n)
    (hu : ∃ w, u = listCode w) (e : Initial t u n) : Best B u n := by
  intro j hj x hx dx v hv eq y hy dy
  obtain ⟨a,rfl⟩ := mem_range.mp hx
  obtain ⟨b,db⟩ := ht _ hj
  have ab := digit_unique hu dx (e j hj b db)
  subst a
  apply bt j hj _ (nat_mem_numbers b) db v hv _ y hy dy
  exact initial_iff.mpr fun i hi c dc => initial_iff.mp eq i hi c (e i (hi.trans hj) c dc)

theorem best_exists {B : Z} (words : Words B) (ne : ∃ t, t ∈ B)
    (ext : ∀ t ∈ B, ∃ u ∈ B, t ⊆ u ∧ ¬ u ⊆ t) (n : ℕ) :
    ∃ t ∈ B, Long t n ∧ Best B t n := by
  classical
  induction n with
  | zero =>
    obtain ⟨t,ht⟩ := ne
    exact ⟨t,ht,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨t,ht,len,bt⟩ := ih
    have ex : ∃ a, ∃ u ∈ B, Initial t u n ∧ digit u n a := by
      obtain ⟨u,hu,s,ns⟩ := ext t ht
      obtain ⟨a,ha⟩ := extend_digit (words t ht) (words u hu) s ns len
      exact ⟨a,u,hu,fun _ _ _ h => s h,ha⟩
    obtain ⟨u,hu,e,du⟩ := Nat.find_spec ex
    refine ⟨u,hu,long_of_digit (words u hu) du,fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with l|rfl
    · exact best_extend len bt (words u hu) e j l
    intro a ha au v hv eq b hb bv bad
    obtain ⟨m,rfl⟩ := mem_range.mp ha
    obtain ⟨k,rfl⟩ := mem_range.mp hb
    have em := digit_unique (words u hu) au du
    apply Nat.find_min ex ((nat_nat.mp bad).trans_eq em)
    exact ⟨v,hv,fun i hi c dc => initial_iff.mp eq i hi c (e i hi c dc),bv⟩

theorem best_same {B t u : Z} (words : Words B) (ht : t ∈ B) (hu : u ∈ B)
    {n} (lt : Long t n) (lu : Long u n) (bt : Best B t n) (bu : Best B u n) :
    Initial t u n ∧ Initial u t n := by
  suffices ∀ k ≤ n, Initial t u k ∧ Initial u t k from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro h
    obtain ⟨e,f⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨a,da⟩ := lt _ h
    obtain ⟨b,db⟩ := lu _ h
    have no1 := bt _ h _ (nat_mem_numbers a) da u hu (initial_iff.mpr e) _
      (nat_mem_numbers b) db
    have no2 := bu _ h _ (nat_mem_numbers b) db t ht (initial_iff.mpr f) _
      (nat_mem_numbers a) da
    have ab : a = b := le_antisymm (le_of_not_gt (mt nat_nat.mpr no1))
      (le_of_not_gt (mt nat_nat.mpr no2))
    subst b
    constructor
    · intro i hi c dc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
      · exact e i l c dc
      · rw [digit_unique (words t ht) dc da]
        exact db
    · intro i hi c dc
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
      · exact f i l c dc
      · rw [digit_unique (words u hu) dc db]
        exact da

theorem win_unique {B : Z} (words : Words B) {n a b}
    (ha : WinDigit B (nat n) (nat a)) (hb : WinDigit B (nat n) (nat b)) :
    a = b := by
  obtain ⟨t,ht,da,bt⟩ := ha
  obtain ⟨u,hu,db,bu⟩ := hb
  have e := (best_same words ht hu (long_of_digit (words t ht) da)
    (long_of_digit (words u hu) db) (good_iff.mp bt) (good_iff.mp bu)).1
  exact digit_unique (words u hu) (e n n.lt_succ_self a da) db

theorem internalBranch (z : ZFModel M) {X : Z} (hX : X ∈ M)
    (words : Words X)
    (closed : ∀ t ∈ X, ∀ w : List ℕ, listCode w ⊆ t → listCode w ∈ X)
    {p : ℕ → ℕ} (hp : ∀ n, listCode (before p n) ∈ X) :
    ∃ q, playIn M q ∧ ∀ n, listCode (before q n) ∈ X := by
  obtain ⟨B,hb,s,ne,ext⟩ := badNodes z hX hp
  have wb : Words B := fun t h => words t (s h)
  have ex (n : ℕ) : ∃ a, WinDigit B (nat n) (nat a) := by
    obtain ⟨t,ht,len,bt⟩ := best_exists wb ne ext (n+1)
    obtain ⟨a,da⟩ := len n n.lt_succ_self
    exact ⟨a,t,ht,da,good_iff.mpr bt⟩
  choose q hq using ex
  refine ⟨q,?_,fun n => ?_⟩
  · have hm := digitSet_mem z hb
    have e : playCode q = ZFSet.sep (fun p => ∃ i ∈ numbers, ∃ a ∈ numbers,
        p = pair i a ∧ WinDigit B i a) (prod numbers numbers) := by
      refine ZFSet.ext fun x => ?_
      rw [mem_sep]
      constructor
      · intro hx
        obtain ⟨i,rfl⟩ := mem_range.mp hx
        exact ⟨pair_mem_prod.mpr ⟨nat_mem_numbers _,nat_mem_numbers _⟩,_,
          nat_mem_numbers i,_,nat_mem_numbers (q i),rfl,hq i⟩
      · rintro ⟨_,i,hi,a,ha,rfl,k⟩
        obtain ⟨n,rfl⟩ := mem_range.mp hi
        obtain ⟨b,rfl⟩ := mem_range.mp ha
        exact (mem_graph _ n _).mpr (congrArg nat (win_unique wb (hq n) k))
    unfold playIn
    rwa [e]
  · obtain ⟨t,ht,len,bt⟩ := best_exists wb ne ext n
    apply closed t (s ht)
    intro u hu
    obtain ⟨i,rfl⟩ := mem_range.mp hu
    have hv : pair (nat i.val) (nat ((before q n).get i)) ∈ listCode (before q n) := by
      rw [listCode,mem_range]
      exact ⟨i,rfl⟩
    obtain ⟨hi,e⟩ := before_digit.mp hv
    obtain ⟨a,da⟩ := len _ hi
    have good : Good B t (nat i.val) :=
      good_iff.mpr fun k h => bt k (h.trans_le hi)
    have b := win_unique wb (hq i.val) ⟨t,ht,da,good⟩
    rw [← e,b]
    exact da

end IU821Internal
