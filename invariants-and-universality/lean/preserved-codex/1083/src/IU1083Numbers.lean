import IU1083Runs

/-! Membership definitions of addition, multiplication and the exact
natural pairing operation used by Encodable and the retained ordinal code. -/
noncomputable section
namespace IU1083.FO.Numbers
open IU1082 IUActualGroundForcing ZFSet Represented
variable {n : ℕ} {M x y z : Z}

def Binary (f : ℕ → ℕ → ℕ) (x y z : Z) :=
  ∃ i j : ℕ, x = nat i ∧ y = nat j ∧ z = nat (f i j)

theorem binary_iff (f : ℕ → ℕ → ℕ) (i j : ℕ) (z : Z) :
    Binary f (nat i) (nat j) z ↔ z = nat (f i j) := by
  constructor
  · rintro ⟨k,l,h,t,e⟩
    rwa [nat_injective h,nat_injective t]
  · exact fun h => ⟨i,j,rfl,rfl,h⟩

abbrev Plus := Binary (· + ·)
abbrev Times := Binary (· * ·)
abbrev Pairing := Binary Nat.pair

theorem iter (b : Basic M) {r : Z → Z → Prop} (f : ℕ → ℕ)
    (h : ∀ i v, r (nat (f i)) v ↔ v = nat (f (i+1))) (hy : y ∈ M) :
    Run M (nat n) (nat (f 0)) y r ↔ y = nat (f n) := by
  rw [run_iff b hy]
  constructor
  · intro t
    generalize he : nat (f 0) = x at t
    clear hy
    induction t with
    | nil => exact he.symm
    | snoc _ _ k ih =>
      rw [ih he] at k
      exact (h _ _).mp k
  · rintro rfl
    clear hy
    induction n with
    | zero => exact .nil (natural b _)
    | succ n ih => exact .snoc ih (natural b _) ((h n _).mpr rfl)

theorem plus_def (i j k : Fin n) :
    Represented (fun _ e => Plus (e i) (e j) (e k)) := by
  have h : Represented (fun M e => Number (e i) ∧ Number (e j) ∧
      Run M (e j) (e i) (e k) (fun u v => v = insert u u)) := by
    apply both (number_def i)
    apply both (number_def j)
    exact run_def j i k (fun _ _ u v => v = insert u u) (fun _ u v => succ_def u v)
  refine h.change fun M b e he => ?_
  have r (s t : ℕ) (z : Z) (hz : z ∈ M) :=
    iter (n := t) b (r := fun u v => v = insert u u) (fun n => s+n)
      (fun _ _ => by rw [← Nat.add_assoc,Sentences.succ_eq]) (y := z) hz
  constructor
  · rintro ⟨⟨s,hx⟩,⟨t,hy⟩,u⟩
    rw [← hx,← hy] at u ⊢
    exact (binary_iff _ _ _ _).mpr ((r s t _ (he k)).mp u)
  · rintro ⟨s,t,hx,hy,u⟩
    exact ⟨⟨s,hx.symm⟩,⟨t,hy.symm⟩,by rw [hx,hy]; exact (r s t _ (he k)).mpr u⟩

theorem times_def (i j k : Fin n) :
    Represented (fun _ e => Times (e i) (e j) (e k)) := by
  have h : Represented (fun M e => Number (e i) ∧ Number (e j) ∧
      ∃ z ∈ M, z = nat 0 ∧ Run M (e j) z (e k) (fun u v => Plus u (e i) v)) := by
    apply both (number_def i)
    apply both (number_def j)
    apply Represented.some
    apply both
    · apply zero_def
    exact run_def j.succ 0 k.succ (fun _ e u v => Plus u (e i.succ) v)
      (fun f u v => plus_def u (f i.succ) v)
  refine h.change fun M b e he => ?_
  have r (s t : ℕ) : Run M (nat t) (nat 0) (e k) (fun u v => Plus u (nat s) v) ↔
      e k = nat (s*t) := by
    simpa only [Nat.mul_zero] using iter (n := t) b
      (r := fun u v => Plus u (nat s) v) (fun n => s*n)
      (fun _ _ => by rw [Plus,binary_iff,Nat.mul_succ]) (he k)
  constructor
  · rintro ⟨⟨s,hx⟩,⟨t,hy⟩,_,_,rfl,u⟩
    rw [← hx,← hy] at u ⊢
    exact (binary_iff _ _ _ _).mpr ((r s t).mp u)
  · rintro ⟨s,t,hx,hy,u⟩
    exact ⟨⟨s,hx.symm⟩,⟨t,hy.symm⟩,_,natural b 0,rfl,by rw [hx,hy]; exact (r s t).mpr u⟩

def Index (M x y z : Z) :=
  (x ∈ y ∧ ∃ w ∈ M, Times y y w ∧ Plus w x z) ∨
  (x ∉ y ∧ ∃ w ∈ M, ∃ v ∈ M, Times x x w ∧ Plus w x v ∧ Plus v y z)

theorem index_iff (b : Basic M) (i j : ℕ) (z : Z) :
    Index M (nat i) (nat j) z ↔ z = nat (Nat.pair i j) := by
  unfold Index
  rw [nat_lt,Nat.pair]
  split
  next h =>
    simp only [h,true_and,not_true,false_and,or_false,Times,binary_iff]
    constructor
    · rintro ⟨_,_,rfl,p⟩
      exact (binary_iff _ _ _ _).mp p
    · exact fun t => ⟨_,natural b _,rfl,(binary_iff _ _ _ _).mpr t⟩
  next h =>
    simp only [h,false_and,not_false_eq_true,true_and,false_or,Times,binary_iff]
    constructor
    · rintro ⟨_,_,_,_,rfl,p,q⟩
      rw [Plus,binary_iff] at p
      subst_vars
      exact (binary_iff _ _ _ _).mp q
    · exact fun t => ⟨_,natural b _,_,natural b _,rfl,(binary_iff _ _ _ _).mpr rfl,
        (binary_iff _ _ _ _).mpr t⟩

theorem pairing_def (i j k : Fin n) :
    Represented (fun _ e => Pairing (e i) (e j) (e k)) := by
  have h : Represented (fun M e => Number (e i) ∧ Number (e j) ∧ Index M (e i) (e j) (e k)) := by
    apply both (number_def i)
    apply both (number_def j)
    unfold Index
    apply either
    · apply both (member i j)
      apply Represented.some
      apply both
      · apply times_def
      · apply plus_def
    apply both (member i j).no
    apply Represented.some
    apply Represented.some
    apply both
    · apply times_def
    apply both <;> apply plus_def
  refine h.change fun M b e _ => ?_
  constructor
  · rintro ⟨⟨s,hx⟩,⟨t,hy⟩,u⟩
    rw [← hx,← hy] at u ⊢
    exact (binary_iff _ _ _ _).mpr ((index_iff b s t _).mp u)
  · rintro ⟨s,t,hx,hy,u⟩
    exact ⟨⟨s,hx.symm⟩,⟨t,hy.symm⟩,by rw [hx,hy]; exact (index_iff b s t _).mpr u⟩

theorem coding : ∀ᶠ M in finiteZFC, Counted.Coding M := by
  have h : Represented (fun M (e : Env 3) => ∃ i ∈ M, ∃ j ∈ M, Pairing i j (e 0) ∧
      ∃ x ∈ e 1, ∃ y ∈ e 1, pair x i ∈ e 2 ∧ pair y j ∈ e 2 ∧ (i = j ∨ x ∈ y)) := by
    apply Represented.some
    apply Represented.some
    apply both
    · apply pairing_def
    apply existsIn
    apply existsIn
    apply both
    · apply pairMem
    apply both
    · apply pairMem
    apply either
    · apply equal
    · apply member
  filter_upwards [basic,h.sep] with M b k a g ha hg
  convert k _ ((nilIn.push hg).push ha) _ b.infinity using 1
  apply ZFSet.ext
  intro z
  rw [Counted.relationIndices,mem_sep,mem_sep]
  simp only [Fin.cons_zero]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i,j,e,x,hx,y,hy,p,q,r⟩
    exact ⟨_,natural b i,_,natural b j,(binary_iff _ _ _ _).mpr e,
      x,hx,y,hy,p,q,r.imp_left (congrArg nat)⟩
  · rintro ⟨_,_,_,_,⟨i,j,rfl,rfl,e⟩,x,hx,y,hy,p,q,r⟩
    exact ⟨i,j,e,x,hx,y,hy,p,q,r.imp_left (fun h => nat_injective h)⟩

end IU1083.FO.Numbers
