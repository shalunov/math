import IU1083Statement

/-! An absolute measure test using ground open brackets. At unions the
outer covers are compared one at a time, and only finitely many closed
inner approximants are needed. The tests on covers use finite words. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

open scoped ENNReal
namespace Bracket

def view (U : Z) : Set Cantor := {x | ∃ w, tag w ∈ U ∧ x ∈ wordCylinder w}

def stage (U : Z) (n : ℕ) : Set Cantor :=
  {x | ∃ w : Word, w.length ≤ n ∧ tag w ∈ U ∧ x ∈ wordCylinder w}

open InvariantsUniversality.Chapter4.Eggleston hiding Cantor

/-- Number of words of length n with a listed initial segment. No
quantification over infinite paths is used by this finite test. -/
def marked (U : Z) (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun s => ∃ w, tag w ∈ U ∧ w <+: List.ofFn s)

def price (U : Z) : ℝ≥0∞ := ⨆ n, ((marked U n).card : ℝ≥0∞) / 2^n

theorem cylinder_fin {n : ℕ} (s : Fin n → Bool) (x : Cantor) :
    x ∈ wordCylinder (List.ofFn s) ↔ ∀ i : Fin n, x i.val = s i := by
  rw [mem_wordCylinder_iff]
  constructor
  · intro h i
    simpa using h i.val (by simp)
  · intro h i hi
    simp only [List.length_ofFn] at hi
    simpa using h ⟨i,hi⟩

theorem weight (n : ℕ) (S : Finset (Fin n → Bool)) :
    fairHaar (⋃ s ∈ S, wordCylinder (List.ofFn s)) = (S.card : ℝ≥0∞) / 2^n := by
  let d := fairHaar (cylinder (fun _ => false) n)
  have w (s : Fin n → Bool) : fairHaar (wordCylinder (List.ofFn s)) = d := by
    obtain ⟨x,hx⟩ := wordCylinder_nonempty (List.ofFn s)
    rw [← cylinder_eq_wordCylinder hx,List.length_ofFn]
    exact haar_cylinder_eq n _ _
  have mass (F : Finset (Fin n → Bool)) :
      fairHaar (⋃ s ∈ F, wordCylinder (List.ofFn s)) = (F.card : ℝ≥0∞) * d := by
    rw [measure_biUnion_finset]
    · simp only [w,Finset.sum_const,nsmul_eq_mul]
    · intro s _ t _ h
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact h (funext fun i => ((cylinder_fin s x).mp hx i).symm.trans
        ((cylinder_fin t x).mp hy i))
    · exact fun _ _ => (isOpen_wordCylinder _).measurableSet
  have e : (⋃ s ∈ (Finset.univ : Finset (Fin n → Bool)), wordCylinder (List.ofFn s)) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_biUnion (Finset.mem_univ (fun i : Fin n => x i.val))
      ((cylinder_fin _ x).mpr fun _ => rfl)
  have eq := mass Finset.univ
  rw [e,measure_univ,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at eq
  rw [mass,ENNReal.eq_inv_of_mul_eq_one_left eq.symm,div_eq_mul_inv]

theorem finite_price (U : Z) (n : ℕ) :
    fairHaar (stage U n) = ((marked U n).card : ℝ≥0∞) / 2^n := by
  rw [← weight]
  congr 1
  ext x
  simp only [Set.mem_iUnion,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨w,hw,ht,hx⟩
    let s := fun i : Fin n => x i.val
    have hs : x ∈ wordCylinder (List.ofFn s) := (cylinder_fin _ x).mpr (fun _ => rfl)
    refine ⟨s,⟨w,ht,?_⟩,hs⟩
    rcases prefix_or_prefix_of_mem_wordCylinder hx hs with h|h
    · exact h
    · rw [h.eq_of_length_le (by simpa using hw)]
  · rintro ⟨s,⟨w,ht,h⟩,hx⟩
    exact ⟨w,by simpa using h.length_le,ht,h.wordCylinder_subset hx⟩


theorem price_eq (U : Z) : price U = fairHaar (view U) := by
  have h : Monotone (stage U) := by
    rintro _ _ h x ⟨w,hw,k,e⟩
    exact ⟨w,hw.trans h,k,e⟩
  have e : view U = ⋃ n, stage U n := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨w,hw,k⟩
      exact ⟨_,w,le_rfl,hw,k⟩
    · rintro ⟨n,w,_,hw,k⟩
      exact ⟨w,hw,k⟩
  rw [e, h.measure_iUnion]
  simp only [price,finite_price]

def covers (U : Z) (w : Word) : Prop :=
  ∃ n : ℕ, ∀ v : Word, w <+: v → n ≤ v.length → ∃ u, tag u ∈ U ∧ u <+: v

theorem covers_sound {U : Z} {w : Word} (h : covers U w) : wordCylinder w ⊆ view U := by
  rintro x hx
  obtain ⟨n,k⟩ := h
  let v := (res x (w.length+n)).reverse
  have hlen : v.length = w.length + n := by simp [v]
  have hv : x ∈ wordCylinder v := by simp [v]
  have hw : w <+: v := by
    rcases prefix_or_prefix_of_mem_wordCylinder hx hv with a | a
    · exact a
    · rw [a.eq_of_length_le (by omega)]
  obtain ⟨u,hu,e⟩ := k v hw (by omega)
  exact ⟨u,hu,e.wordCylinder_subset hv⟩

def inside (U V : Z) := ∀ w, tag w ∈ U → covers V w

theorem inside_sound {U V : Z} (h : inside U V) : view U ⊆ view V := by
  rintro x ⟨w,hw,hx⟩
  exact covers_sound (h w hw) hx

def finiteCover (L : ℕ → Z) (n : ℕ) (V : Z) : Prop :=
  ∀ w : Word, (∀ i < n, ∃ u, tag u ∈ L i ∧ u <+: w) → covers V w

theorem finite_sound {L : ℕ → Z} {n : ℕ} {V : Z} (h : finiteCover L n V)
    {x : Cantor} (hx : ∀ i < n, x ∈ view (L i)) : x ∈ view V := by
  have k : ∃ w : Word, x ∈ wordCylinder w ∧ ∀ i < n, ∃ u, tag u ∈ L i ∧ u <+: w := by
    clear h
    induction n with
    | zero => exact ⟨[],by simp,by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,k⟩ := ih (fun i hi => hx i (by omega))
      obtain ⟨u,hu,t⟩ := hx n (by omega)
      rcases prefix_or_prefix_of_mem_wordCylinder hw t with a | a
      · refine ⟨u,t,fun i hi => ?_⟩
        by_cases e : i = n
        · exact e.symm ▸ (show ∃ v, tag v ∈ L n ∧ v <+: u from ⟨u,hu,List.prefix_refl _⟩)
        obtain ⟨v,hv,r⟩ := k i (by omega)
        exact ⟨v,hv,r.trans a⟩
      · refine ⟨w,hw,fun i hi => ?_⟩
        by_cases e : i = n
        · subst i; exact ⟨u,hu,a⟩
        exact k i (by omega)
  obtain ⟨w,hw,t⟩ := k
  exact covers_sound (h _ t) hw

/-- The code for U covers the event. L covers its complement. All the
relations checked at each node are on words and natural numbers. -/
inductive Cert (M : Z) : Code → Z → Z → Prop where
  | bit (i : ℕ) (L U : Z)
      (cover : ∀ w : Word, ∀ h : i < w.length,
        covers (if w[i] then U else L) w) : Cert M (.bit i) L U
  | neg {a L U} : Cert M a L U → Cert M a.neg U L
  | join {a : ℕ → Code} {L U : Z} (l u : ℕ → Z) (n : ℕ)
      (hl : graph l ∈ M) (hu : graph u ∈ M)
      (sub : ∀ i, Cert M (a i) (l i) (u i))
      (out : ∀ i, inside (u i) U) (inn : finiteCover l n L) : Cert M (.join a) L U

theorem sound {a : Code} {L U : Z} (h : Cert M a L U) :
    a.denote ⊆ view U ∧ a.denoteᶜ ⊆ view L := by
  induction h with
  | bit i L U k =>
    have t (x : Cantor) : x ∈ view (if x i then U else L) := by
      let w := (res x (i+1)).reverse
      have hx : x ∈ wordCylinder w := by unfold w; rw [wordCylinder_reverse_res]; exact self_mem_cylinder _ _
      have hi : i < w.length := by simp [w]
      rw [mem_wordCylinder_iff.mp hx i hi]
      exact covers_sound (k w hi) hx
    constructor
    · intro x hx
      change x i = true at hx
      simpa [hx] using t x
    · intro x hx
      change x i ≠ true at hx
      simpa [hx] using t x
  | neg _ ih => simpa only [Code.denote,compl_compl] using ih.symm
  | join l u n _ _ _ out inn ih =>
    rw [Code.denote]
    constructor
    · intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact inside_sound (out i) ((ih i).1 hi)
    · intro x hx
      exact finite_sound inn fun i _ => (ih i).2 (fun e => hx (Set.mem_iUnion.mpr ⟨i,e⟩))

def Small (M : Z) (a : Code) (q : ℝ≥0∞) :=
  ∃ L ∈ M, ∃ U ∈ M, Cert M a L U ∧ price U < q

/-- Internal regularity in terms of finite-word prices only. -/
def Regular (M : Z) : Prop := ∀ a : Code, a.raw ∈ M → ∀ ε : ℝ≥0∞, 0 < ε →
  ∃ L ∈ M, ∃ U ∈ M, Cert M a L U ∧ price U + price L < 1 + ε

theorem small_iff (reg : Regular M) {a : Code} (ha : a.raw ∈ M) (q : ℝ≥0∞) :
    Small M a q ↔ fairHaar a.denote < q := by
  constructor
  · rintro ⟨L,_,U,_,t,h⟩
    rw [price_eq] at h
    exact lt_of_le_of_lt (measure_mono (sound t).1) h
  · intro h
    obtain ⟨L,hL,U,hU,t,k⟩ := reg a ha (q - fairHaar a.denote) (tsub_pos_of_lt h)
    refine ⟨L,hL,U,hU,t,?_⟩
    have le : fairHaar a.denoteᶜ ≤ price L := by
      rw [price_eq]; exact measure_mono (sound t).2
    have eq : 1 + (q - fairHaar a.denote) = q + fairHaar a.denoteᶜ := by
      calc
        _ = (fairHaar a.denote + fairHaar a.denoteᶜ) + (q - fairHaar a.denote) := by
          rw [measure_add_measure_compl a.measurable,measure_univ]
        _ = _ := by rw [add_right_comm,add_tsub_cancel_of_le h.le]
    rw [eq] at k
    exact lt_of_not_ge fun hq => k.not_ge (add_le_add hq le)

theorem null_iff (reg : Regular M) {a : Code} (ha : a.raw ∈ M) :
    (∀ q : ℝ≥0∞, 0 < q → Small M a q) ↔ fairHaar a.denote = 0 := by
  simp_rw [small_iff reg ha]
  exact ⟨fun h => by_contra fun hn => (h _ (pos_iff_ne_zero.mpr hn)).false,
    fun e q h => e.symm ▸ h⟩

end Bracket

theorem ordinary (M : Z) : OrdinaryNull M := by
  refine ⟨fun a ha => ?_,fun _ => Iff.rfl⟩
  rw [RandomRaw.carrier,mem_sep]
  constructor
  · exact fun h => by_contra fun hn => h ⟨ha,a,rfl,hn⟩
  · rintro h ⟨_,b,e,k⟩
    exact k (Code.raw_injective e ▸ h)

end IU1083
