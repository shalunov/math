module

public import BorelProof.Polynomial

/-!
# Finite palettes, stabilizer profiles and barriers for the kernel
-/

/-! ## Bits -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K : Subgroup G} {m p l : ℕ}

theorem nil_kernel_base [Group.IsNilpotent K] [MeasurableSpace X] [Countable G]
    [StandardBorelSpace X] (ha : BorelAction G X)
    (hs : Test S) (sub : S ⊆ (K : Set G)) :
    Works (Subgroup.closure S) (Subgroup.closure S) X
      (packingConstant (deg (Group.nilpotencyClass K) S.ncard)+1) :=
  ((nil_poly hs.fin hs.one sub le_rfl).packing hs).works ha

abbrev Mask (p l : ℕ) := Fin p → Fin l × Bool

theorem mask_exists (f : Fin m ↪ (Fin l → Bool)) (hl : 0 < l)
    (i : Fin m) (A : Set (Fin m)) (bound : A.ncard ≤ p) :
    ∃ w : Mask p l, (∀ j, f i (w j).1 = (w j).2) ∧
      ∀ k ∈ A, k ≠ i → ∃ j, f k (w j).1 ≠ (w j).2 := by
  obtain ⟨ind⟩ : Nonempty (A ↪ Fin p) :=
    Function.Embedding.nonempty_of_card_le (by rw [fintypeCard_eq_ncard, Fintype.card_fin]; exact bound)
  have diff (k : A) : ∃ r : Fin l, k.val ≠ i → f k.val r ≠ f i r := by
    by_cases h : k.val = i
    · exact ⟨⟨0,hl⟩,fun hh => False.elim (hh h)⟩
    · exact (Function.ne_iff.mp (f.injective.ne h)).imp (fun _ d _ => d)
  choose bit good using diff
  let g : Fin p → Fin l := Function.extend ind bit (fun _ => ⟨0,hl⟩)
  refine ⟨fun j => (g j, f i (g j)), fun _ => rfl, ?_⟩
  intro k hk h
  refine ⟨ind ⟨k,hk⟩, ?_⟩
  change f k (g (ind ⟨k,hk⟩)) ≠ f i (g (ind ⟨k,hk⟩))
  unfold g
  rw [ind.injective.extend_apply]
  exact good ⟨k,hk⟩ h

theorem mask_reduction (budget : m ≤ 2^l) (hl : 0 < l) (p : ℕ) :
    ∃ t : Fin m → Set (Fin m) → Fin ((l*2)^p),
      ∀ i j A B, A.ncard ≤ p → B.ncard ≤ p → j ∈ A → t i A = t j B → i = j := by
  obtain ⟨f⟩ : Nonempty (Fin m ↪ (Fin l → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using budget)
  have ex (i : Fin m) (A : Set (Fin m)) :
      ∃ w : Mask p l, (∀ j, f i (w j).1 = (w j).2) ∧
        (A.ncard ≤ p → ∀ k ∈ A, k ≠ i → ∃ j, f k (w j).1 ≠ (w j).2) := by
    by_cases h : A.ncard ≤ p
    · obtain ⟨w,a,b⟩ := mask_exists f hl i A h
      exact ⟨w,a,fun _ => b⟩
    exact ⟨fun _ => (⟨0,hl⟩,f i ⟨0,hl⟩),fun _ => rfl,fun u => False.elim (h u)⟩
  choose w good using ex
  obtain ⟨e⟩ : Nonempty (Mask p l ↪ Fin ((l*2)^p)) :=
    Function.Embedding.nonempty_of_card_le (by simp [Mask])
  refine ⟨fun i A => e (w i A),?_⟩
  intro i j A B hA _ hj eq
  by_contra ne
  obtain ⟨r,hr⟩ := (good i A).2 hA _ hj (Ne.symm ne)
  rw [e.injective eq] at hr
  exact hr ((good j B).1 r)

end Weiss
end
end

/-! ## Hue -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K : Subgroup G} {m p l : ℕ} {t : G}
variable {I J : Type*} [MeasurableSpace X] {f : X → I}

def Fibers (f : X → I) := ∀ i, Borel (fun x => f x = i)

theorem Fibers.map [Countable I] (hf : Fibers f) (g : I → J) :
    Fibers (fun x => g (f x)) := by
  intro j
  refine (borel_ex fun i => (hf i).and (borel_const (g i = j))).congr ?_
  intro x
  simp

theorem Fibers.pair {g : X → J} (hf : Fibers f) (hg : Fibers g) :
    Fibers (fun x => (f x, g x)) := by
  rintro ⟨i,j⟩
  exact ((hf i).and (hg j)).congr fun _ => by simp

theorem Fibers.comp {π : X → X} (hf : Fibers f) (hp : Measurable π) :
    Fibers (fun x => f (π x)) :=
  fun _ => (hf _).comp hp

def palette (S : Set G) (f : X → I) (x : X) := (fun g : G => f (g • x)) '' S

variable [Countable G]

theorem Fibers.palette [Countable I] (hf : Fibers f) (ha : BorelAction G X) (S : Set G) :
    Fibers (Weiss.palette S f) := by
  intro A
  have mem (i : I) : Borel (fun x => i ∈ Weiss.palette S f x) :=
    borel_ex (p := fun g x => g ∈ S ∧ f (g • x) = i) fun g =>
      (borel_const (g ∈ S)).and ((hf i).comp (ha g))
  exact (borel_all fun i => (mem i).iff (borel_const (i ∈ A))).congr
    fun x => Set.ext_iff.symm

def Thin (S : Set G) (d : ℕ) (f : X → I) := ∀ x, (palette S f x).ncard ≤ d

theorem Thin.reduce {f : X → Fin m} (hf : Fibers f) (ha : BorelAction G X)
    (thin : Thin S p f) (budget : m ≤ 2^l) (hl : 0 < l) (t : G) :
    ∃ g : X → Fin ((l*2)^p), Fibers g ∧
      ∀ x y, Step S (t • x) y → g x = g y → f x = f y := by
  obtain ⟨mask,good⟩ := mask_reduction budget hl p
  refine ⟨_, (hf.pair ((hf.palette ha S).comp (ha t))).map
    (fun pair => mask pair.1 pair.2), ?_⟩
  rintro x y ⟨s,hs,rfl⟩ e
  exact good _ _ _ _ (thin _) (thin _) (mem_image_of_mem _ hs) e

omit [Countable G] in
theorem Net.thin {π : X → X} (net : Net S π)
    (hs : Test S) (ht : Test T) (sep : T * T ⊆ S)
    (packing : (T * (S ^ 3)).ncard ≤ T.ncard * D) (g : X → I) :
    Thin S D (fun x => g (π x)) := by
  intro x
  let Z := range π
  have ind : Indep (Adj S) Z := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    exact h.2 (net.unique _ _ h.1)
  let Y := (fun a : G => π (a • x)) '' S
  have near : ∀ y ∈ Y, Step (S ^ 3) x y := by
    rintro _ ⟨a,ha,rfl⟩
    exact ((net.close _).comp (show Step S x (a • x) from ⟨a,ha,rfl⟩)).mono
      (by rw [← sq]; exact pow_subset_pow_right hs.one (by decide))
  have sub : Y ⊆ Z := by rintro _ ⟨a,_,rfl⟩; exact ⟨_,rfl⟩
  have bound := ind.count sub T _ ht (hs.pow 3) sep x near packing
  have eq : palette S (fun x => g (π x)) x = g '' Y := by
    unfold Y palette
    rw [image_image]
  rw [eq]
  exact (ncard_image_le (hs.fin.image _)).trans bound

end Weiss
end
end

/-! ## Estimate -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

/-- Uniform elementary control of palettes, including before any tests are known. -/
def Controlled (f : ℕ → ℕ) := ∃ e : ℕ, ∀ d : ℕ, 2 ≤ d → f d ≤ d^e

variable {f g : ℕ → ℕ} {d c e a b j R m : ℕ}

theorem Controlled.id : Controlled (fun d => d) := ⟨1,fun _ _ => by simp⟩

theorem Controlled.const (a : ℕ) : Controlled (fun _ => a) :=
  ⟨a,fun d hd => Nat.le_of_succ_le (by
    simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using
      pow_succ_lower a (show 0 < d-1 by omega))⟩

theorem Controlled.mul (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun d => f d * g d) := by
  obtain ⟨e,h⟩ := hf
  obtain ⟨i,k⟩ := hg
  exact ⟨e+i,fun d hd => by rw [pow_add]; exact Nat.mul_le_mul (h d hd) (k d hd)⟩

theorem Controlled.add (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun d => f d + g d) := by
  obtain ⟨e,h⟩ := hf
  obtain ⟨i,k⟩ := hg
  refine ⟨max e i + 1,fun d hd => ?_⟩
  rw [pow_succ]
  have he := (h d hd).trans (Nat.pow_le_pow_right (by omega) (le_max_left e i))
  have hi := (k d hd).trans (Nat.pow_le_pow_right (by omega) (le_max_right e i))
  exact (Nat.add_le_add he hi).trans
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hd)

theorem Controlled.power (hf : Controlled f) (k : ℕ) :
    Controlled (fun d => f d ^ k) := by
  obtain ⟨e,h⟩ := hf
  exact ⟨e*k,fun d hd => by rw [pow_mul]; exact Nat.pow_le_pow_left (h d hd) _⟩

theorem Controlled.compose (hf : Controlled f) (hg : Controlled g)
    (lo : ∀ d, 2 ≤ d → 2 ≤ g d) : Controlled (fun d => f (g d)) := by
  obtain ⟨e,h⟩ := hf
  obtain ⟨i,k⟩ := hg
  exact ⟨i*e,fun d hd => by rw [pow_mul]; exact (h _ (lo d hd)).trans (Nat.pow_le_pow_left (k _ hd) _)⟩

theorem deg_control (c : ℕ) : Controlled (deg c) := by
  induction c with
  | zero => exact Controlled.const 0
  | succ c ih =>
    have id := Controlled.id
    have u := (id.mul id).mul ((id.add (.const 1)).power c)
    have v := (id.add (.const 2)).add (.const (2*c))
    refine id.add (v.mul (ih.compose u ?_))
    intro d hd
    exact hd.trans ((Nat.le_mul_of_pos_right _ (show 0 < d by omega)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))

def Degree (c e : ℕ) := 6 ≤ e ∧ ∀ d : ℕ, 2 ≤ d → deg c d ≤ d^e

theorem degree_exists (c : ℕ) : ∃ e, Degree c e := by
  obtain ⟨e,he⟩ := deg_control c
  exact ⟨max 6 e,le_max_left _ _,fun d hd =>
    (he _ hd).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))⟩

def bits (a : ℕ) := 2^(a^4)
def colors (a : ℕ) := 2^bits a

theorem power_two_bound (a : ℕ) : a+1 ≤ 2^a :=
  pow_succ_lower a (by decide : 0 < 1)

theorem bits_pos (a : ℕ) : 0 < bits a := pow_pos (by decide) _

theorem cost_margin (ha : 4 ≤ a) : 11 * a^2 ≤ a^4 := by
  have h : 11 ≤ a^2 := (by decide : 11 ≤ 4^2).trans (Nat.pow_le_pow_left ha _)
  rw [show a^4 = a^2 * a^2 by rw [← pow_add]]
  exact Nat.mul_le_mul_right _ h

theorem compress_cost (ha : 4 ≤ a) (hb : b ≤ a^2) (hj : j ≤ b) :
    (bits b * 2) ^ packingConstant j ≤ colors a := by
  unfold bits colors packingConstant
  rw [← pow_succ,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h : b^4 + 1 ≤ 2^(b*4) := by
    rw [pow_mul]
    exact (Nat.pow_lt_pow_left (power_two_bound b) (by decide : 4 ≠ 0))
  have k : 7 * (7 * 7) ^ j ≤ 2^(3+6*b) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (by decide)
      ((Nat.pow_le_pow_left (by decide : 7*7 ≤ 2^6) j).trans
        (Nat.pow_le_pow_right (by decide) hj))
  refine (Nat.mul_le_mul h k).trans ?_
  rw [← pow_add]
  unfold bits
  have h4 : 4 ≤ a^2 := (by decide : 4 ≤ 4^2).trans (Nat.pow_le_pow_left ha _)
  exact Nat.pow_le_pow_right (by decide) (le_trans (by omega) (cost_margin ha))

theorem initial_cost (ha : 4 ≤ a) (hj : j ≤ a)
    (hR : R+1 ≤ 2^a) (hm : m ≤ (R+1)^j) : 3*m^4+1 ≤ colors a := by
  have h : m ≤ 2^(a*a) :=
    (hm.trans (Nat.pow_le_pow_left hR _)).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_right (pow_pos (by decide) _) hj)
  have hbase : m^4 ≤ 2^(a*a*4) := by rw [pow_mul]; exact Nat.pow_le_pow_left h _
  have hpos : 0 < 2^(a*a*4) := pow_pos (by decide) _
  calc
    _ ≤ 2^2 * 2^(a*a*4) := by omega
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have z := cost_margin ha
      have sq4 : 4 ≤ a*a := (by decide : 4 ≤ 4*4).trans (Nat.mul_le_mul ha ha)
      rw [sq a] at z
      exact (show 2+a*a*4 ≤ a^4 by omega).trans (Nat.le_of_succ_le (power_two_bound _))

theorem next_radius (ha : 4 ≤ a) (hb : 10*a ≤ b)
    (hR : R+1 ≤ 2^(a*2^(m+1))) {r : ℕ} (hr : r ≤ (3*R) * ((1+3*R+1)*7)) :
    2*r+1 ≤ 2^(b*2^m) := by
  calc
    _ ≤ 2^8 * (R+1)^2 := by nlinarith
    _ ≤ 2^8 * (2^(a*2^(m+1)))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h := Nat.mul_le_mul_right (2^m) hb
      have k : a ≤ a*2^m := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
      rw [Nat.mul_assoc] at h
      rw [pow_succ, ← Nat.mul_assoc a]
      omega

end Weiss
end
end

/-! ## Compress -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {F B' : Set G} {I : Type*} {t : G} {K : Subgroup G}
variable {m l p : ℕ}

def twist (t : G) (S : Set G) : Set G := (MulAut.conj t) '' S

theorem Test.twist (hs : Test S) (t : G) : Test (Weiss.twist t S) :=
  ⟨hs.fin.image _, ⟨1,hs.one,map_one _⟩,by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a⁻¹,hs.inv ha,map_inv _ _⟩⟩

theorem Step.twist (st : Step S x y) (t : G) : Step (Weiss.twist t S) (t • x) (t • y) := by
  obtain ⟨a,ha,rfl⟩ := st
  exact ⟨_,mem_image_of_mem _ ha,by rw [MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul]⟩

theorem sub_twist (h : S ⊆ (K : Set G)) (nt : t ∈ Subgroup.normalizer K) :
    twist t S ⊆ (K : Set G) := by
  rintro _ ⟨a,ha,rfl⟩
  exact (Subgroup.mem_normalizer_iff.mp nt _).mp (h ha)

theorem sub_mul (h : S ⊆ (K : Set G)) (k : T ⊆ (K : Set G)) :
    S * T ⊆ (K : Set G) := by
  intro g hg
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hg
  exact K.mul_mem (h ha) (k hb)

theorem sub_pow (h : S ⊆ (K : Set G)) (n : ℕ) :
    S ^ n ⊆ (K : Set G) := fun _ hs => (Subgroup.closure_le K).mpr h (Test.pow_closure _ n hs)

def Frame (t : G) (S : Set G) := S ∪ twist t S ∪ twist t⁻¹ S

theorem Test.frame (hs : Test S) (t : G) : Test (Frame t S) :=
  (hs.union (hs.twist t)).union (hs.twist t⁻¹)

theorem frame_lift {π : X → X} [MeasurableSpace X] (net : Net S π) (hs : Test S)
    (t : G) (xy : Step S x (t⁻¹ • y)) :
    Step (Frame t S ^ 3) (π x) (t⁻¹ • π y) ∧ Step (Frame t S ^ 3) (t • π x) (π y) := by
  have a : S ⊆ Frame t S := fun _ h => .inl (.inl h)
  have b : twist t S ⊆ Frame t S := fun _ h => .inl (.inr h)
  have c : twist t⁻¹ S ⊆ Frame t S := subset_union_right
  have h := (net.close x).symm hs
  have u := (xy.twist t).mono b
  rw [smul_inv_smul] at u
  rw [show Frame t S ^ 3 = Frame t S * (Frame t S * Frame t S) by rw [pow_succ',sq]]
  exact ⟨(((net.close y).twist t⁻¹).mono c).comp ((xy.mono a).comp (h.mono a)),
    ((net.close y).mono a).comp (u.comp ((h.twist t).mono b))⟩

variable [MeasurableSpace X]

def Blocks (K : Subgroup G) (t : G) (S : Set G) (f : X → I) :=
  ∃ C : Set G, C.Finite ∧ C ⊆ (K : Set G) ∧
    ∀ x y, Step S x (t⁻¹ • y) → f x = f y → Step C x (t • x)

structure ColorLevel (K : Subgroup G) (t : G) (S : Set G) (p : ℕ) (f : X → I) : Prop where
  fibers : Fibers f
  thin : Thin S p f
  blocks : Blocks K t S f

theorem blocks_lift (nt : t ∈ Subgroup.normalizer K) {π : X → X} {f : X → I} (net : Net S π)
    (hs : Test S) (sub : S ⊆ (K : Set G))
    (hc : T.Finite) (ht : T ⊆ (K : Set G))
    (lift : ∀ x y, Step S x (t⁻¹ • y) → f x = f y → Step T (π x) (t • π x)) :
    Blocks K t S f := by
  refine ⟨twist t S * (T * S),(hs.twist t).fin.mul (hc.mul hs.fin),
    sub_mul (sub_twist sub nt) (sub_mul ht sub),?_⟩
  intro x y e eq
  exact (((net.close x).symm hs).twist t).comp ((lift x y e eq).comp (net.close x))

structure PackAt (S : Set G) (D : ℕ) : Prop where
  test : Test S
  witness : ∃ T : Set G, Test T ∧ T * T ⊆ S ∧
      (T * (S ^ 3)).ncard ≤ T.ncard * D

variable [Countable G] [StandardBorelSpace X]

theorem PackAt.compress (ha : BorelAction G X) (pk : PackAt S D) (sub : S ⊆ (K : Set G))
    (nt : t ∈ Subgroup.normalizer K) (expands : Frame t S ^ 3 ⊆ U) {f : X → Fin m} (old : ColorLevel K t U p f)
    (budget : m ≤ 2^l) (hl : 0 < l) :
    ∃ g : X → Fin ((l*2)^p), ColorLevel K t S D g := by
  obtain ⟨π,net⟩ := ha.net_map pk.test
  obtain ⟨T,ht,sep,pack⟩ := pk.witness
  obtain ⟨g,hg,good⟩ := old.thin.reduce old.fibers ha budget hl t
  refine ⟨fun x => g (π x),hg.comp net.measurable,net.thin pk.test ht sep pack g,?_⟩
  obtain ⟨C,hc,sc,h⟩ := old.blocks
  apply blocks_lift nt net pk.test sub hc sc
  intro x y e eq
  obtain ⟨a,b⟩ := frame_lift net pk.test t e
  exact h _ _ (a.mono expands) (good _ _ (b.mono expands) eq)

def singleMove (t : G) : Set G := insert t (insert t⁻¹ 1)
omit [Countable G] in
theorem singleMove_test (t : G) : Test (singleMove t) := by
  refine ⟨(((Test.unit G).fin.insert _).insert _),.inr (.inr (Test.unit G).one),?_⟩
  rintro g (h|h|h)
  · rw [h]; exact .inr (.inl rfl)
  · rw [h,inv_inv]; exact .inl rfl
  · exact .inr (.inr ((Test.unit G).inv h))

omit [Countable G] in
theorem singleMove_count (t : G) : (singleMove t).ncard ≤ 3 := by
  have h : (1 : Set G).ncard = 1 := by rw [← singleton_one,ncard_singleton]
  exact (ncard_insert_le _ _).trans (Nat.succ_le_succ
    ((ncard_insert_le _ _).trans (Nat.succ_le_succ h.le)))

theorem PackAt.initial (ha : BorelAction G X) (pk : PackAt S D)
    (sub : S ⊆ (K : Set G)) (nt : t ∈ Subgroup.normalizer K) :
    ∃ g : X → Fin (3*S.ncard^4 + 1), ColorLevel K t S D g := by
  obtain ⟨π,net⟩ := ha.net_map pk.test
  obtain ⟨T,ht,sep,pack⟩ := pk.witness
  let R := (S ^ 2) * singleMove t * (S ^ 2)
  have hr : Test R := (pk.test.pow 2).sandwich (singleMove_test t)
  have cnt : R.ncard ≤ 3*S.ncard^4 := by
    have sqb : (S ^ 2).ncard ≤ S.ncard ^ 2 := by rw [sq,sq]; exact ncard_mul_le pk.test.fin pk.test.fin
    have b := (pk.test.pow 2).fin
    calc
      _ ≤ ((S ^ 2).ncard * (singleMove t).ncard) * (S ^ 2).ncard :=
        (ncard_mul_le (b.mul (singleMove_test t).fin) b).trans (Nat.mul_le_mul_right _ (ncard_mul_le b (singleMove_test t).fin))
      _ ≤ (S.ncard^2 * 3) * S.ncard^2 := Nat.mul_le_mul (Nat.mul_le_mul sqb (singleMove_count t)) sqb
      _ = _ := by rw [Nat.mul_comm (S.ncard^2) 3, Nat.mul_assoc, ← pow_add]
  have degree (x : X) (_ : x ∈ (univ : Set X)) :
      {y | y ∈ univ ∧ Adj R x y}.ncard ≤ 3*S.ncard^4 := by
    have cut : {y | y ∈ univ ∧ Adj R x y} ⊆ (fun a : G => a • x) '' R := fun _ h => h.2.1
    exact (ncard_le_ncard cut (hr.fin.image _)).trans ((ncard_image_le hr.fin).trans cnt)
  obtain ⟨g,hg,good⟩ := (ha.adj hr).color MeasurableSet.univ degree
  refine ⟨fun x => g (π x),(show Fibers g from hg).comp net.measurable,
    net.thin pk.test ht sep pack g,?_⟩
  have sb : Frame t S ⊆ (K : Set G) :=
    union_subset (union_subset sub (sub_twist sub nt)) (sub_twist sub (Subgroup.inv_mem _ nt))
  apply blocks_lift nt net pk.test sub ((pk.test.frame t).pow 3).fin (sub_pow sb 3)
  intro x y e eq
  have r : Step R (π x) (π y) := by
    have a : Step (S ^ 2) (π x) (t⁻¹ • y) := by rw [sq]; exact e.comp ((net.close x).symm pk.test)
    have b : Step (singleMove t) (t⁻¹ • y) y := ⟨t,.inl rfl,smul_inv_smul _ _⟩
    exact (((net.close y).mono (pk.test.inc (by decide : 1 ≤ 2))).comp b).comp a
  have same : π x = π y :=
    by_contra fun ne => good _ (mem_univ _) _ (mem_univ _) ⟨r,ne⟩ eq
  have u := (frame_lift net pk.test t e).2
  rw [← same] at u
  exact u.symm ((pk.test.frame t).pow 3)

end Weiss
end
end

/-! ## Palette -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K : Subgroup G} {t : G} {d c e m r p : ℕ}

theorem frame_count (h : S.Finite) : (Frame t S).ncard ≤ 3*S.ncard := by
  have k (b : G) : (twist b S).ncard ≤ S.ncard :=
    ncard_image_le (f := MulAut.conj b) h
  refine (ncard_union_le _ _).trans ((Nat.add_le_add
    ((ncard_union_le _ _).trans (Nat.add_le_add_left (k t) _)) (k t⁻¹)).trans ?_)
  omega

theorem frame_inclusion : S ⊆ Frame t S := fun _ h => .inl (.inl h)

theorem frame_sub (nt : t ∈ Subgroup.normalizer K) (hs : S ⊆ (K : Set G)) : Frame t S ⊆ (K : Set G) :=
  union_subset (union_subset hs (sub_twist hs nt)) (sub_twist hs (Subgroup.inv_mem _ nt))

theorem twist_word (t : G) (S : Set G) (r : ℕ) :
    twist t (S ^ r) ⊆ twist t S ^ r := by
  induction r with
  | zero =>
    rw [pow_zero,pow_zero]
    rintro _ ⟨a,ha,rfl⟩
    exact mem_one.mpr (by rw [mem_one.mp ha,map_one])
  | succ r ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_mul.mp ha
    rw [map_mul]
    exact mul_mem_mul (ih (mem_image_of_mem _ hb)) (mem_image_of_mem _ hc)

theorem frame_power (t : G) (S : Set G) (r : ℕ) :
    Frame t (S ^ r) ⊆ Frame t S ^ r := by
  refine union_subset (union_subset (pow_subset_pow_left frame_inclusion)
    ((twist_word _ _ _).trans (pow_subset_pow_left ?_)))
      ((twist_word _ _ _).trans (pow_subset_pow_left ?_))
  · exact fun _ h => .inl (.inr h)
  · exact subset_union_right

theorem packed_radius (hs : Test S) (h : Poly S 1 d) (L : ℕ) :
    ∃ r, L ≤ r ∧ r ≤ L*((1+L+1)*7) ∧ PackAt (S^(2*r)) (packingConstant d) := by
  obtain ⟨r,a,b,c⟩ := h.ratio hs L
  refine ⟨r,a,b,hs.pow _,S^r, hs.pow _,?_,?_⟩
  · rw [← pow_add, two_mul]
  · rw [← pow_mul, ← pow_add, show r + 2*r*3 = 7*r by omega]
    exact c

theorem ColorLevel.enlarge [MeasurableSpace X] {f : X → Fin m}
    (h : ColorLevel K t S p f) (le : m ≤ D) :
    ∃ g : X → Fin D, ColorLevel K t S p g := by
  let i := Fin.castLEEmb le
  refine ⟨_,h.fibers.map i,?_,?_⟩
  · intro x
    have e : palette S (fun x => i (f x)) x = i '' palette S f x := by
      unfold palette
      rw [image_image]
    rw [e]
    exact (ncard_image_le (toFinite _)).trans (h.thin x)
  · obtain ⟨C,c1,c2,c3⟩ := h.blocks
    exact ⟨C,c1,c2,fun x y xy e => c3 x y xy (i.injective e)⟩

variable [MeasurableSpace X] [Countable G] [StandardBorelSpace X]
variable [Group.IsNilpotent K]

theorem nil_level (ha : BorelAction G X) (he : Degree (Group.nilpotencyClass K) e)
    (hs : Test S) (sub : S ⊆ (K : Set G)) (hd : 4 ≤ d) (cnt : S.ncard ≤ d)
    (pk : PackAt (S^r) (packingConstant (deg (Group.nilpotencyClass K) d)))
    (fuel : r+1 ≤ 2^(d^e * 2^m)) (nt : t ∈ Subgroup.normalizer K) :
    ∃ f : X → Fin (colors (d^e)),
      ColorLevel K t (S^r) (packingConstant (deg (Group.nilpotencyClass K) d)) f := by
  induction m generalizing S d r with
  | zero =>
    rw [pow_zero,Nat.mul_one] at fuel
    obtain ⟨g,hg⟩ := pk.initial ha (sub_pow sub _) nt
    have a : 4 ≤ d^e := hd.trans (Nat.le_self_pow (by have := he.1; omega) _)
    have h := nil_poly hs.fin hs.one sub cnt r
    rw [Nat.one_mul] at h
    exact hg.enlarge (initial_cost a (he.2 d (by omega)) fuel h)
  | succ m ih =>
    have cnt' : (Frame t S).ncard ≤ 3*d :=
      (frame_count hs.fin).trans (Nat.mul_le_mul_left _ cnt)
    have hs' := hs.frame t
    have sub' := frame_sub nt sub
    obtain ⟨j,hj,bj,hpk⟩ :=
      packed_radius hs' (nil_poly hs'.fin hs'.one sub' cnt') (3*r)
    have a : 4 ≤ d^e := hd.trans (Nat.le_self_pow (by have := he.1; omega) _)
    have b : 10*d^e ≤ (3*d)^e := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ ((by decide : 10 ≤ 3^6).trans
        (Nat.pow_le_pow_right (by decide) he.1))
    have u : (3*d)^e ≤ (d^e)^2 := by
      rw [← pow_mul, Nat.mul_comm e 2, pow_mul, sq]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (show 3 ≤ d by omega)) _
    have ex : (Frame t (S^r))^3 ⊆ (Frame t S)^(2*j) :=
      (pow_subset_pow_left (frame_power t S r)).trans (by
        rw [← pow_mul]; exact pow_subset_pow_right hs'.one (by omega))
    obtain ⟨g,hg⟩ := ih hs' sub' (by omega) cnt' hpk (next_radius a b fuel bj)
    obtain ⟨_,hf⟩ := pk.compress ha (sub_pow sub r) nt ex hg
      (le_refl (colors ((3*d)^e))) (bits_pos _)
    exact hf.enlarge (compress_cost a u (he.2 _ (by omega)))

theorem nil_palette (ha : BorelAction G X) (he : Degree (Group.nilpotencyClass K) e)
    (hs : Test S) (sub : S ⊆ (K : Set G)) (hd : 4 ≤ d) (cnt : S.ncard ≤ d)
    (ht : T.Finite) (inc : T ⊆ Subgroup.closure S) (nt : t ∈ Subgroup.normalizer K) :
    ∃ f : X → Fin (colors (d^e)), Fibers f ∧ Blocks K t T f := by
  obtain ⟨L,hL⟩ := hs.words ht inc
  obtain ⟨r,hr,_,pk⟩ := packed_radius hs (nil_poly hs.fin hs.one sub cnt) L
  have fuel : 2*r+1 ≤ 2^(d^e * 2^(2*r)) := by
    apply (power_two_bound _).trans
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_of_succ_le (power_two_bound _)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)))
  obtain ⟨f,hf⟩ := nil_level ha he hs sub hd cnt pk fuel nt
  obtain ⟨C,hc,cs,good⟩ := hf.blocks
  exact ⟨_,hf.fibers,C,hc,cs,fun x y xy =>
    good x y (xy.mono (hL.trans (pow_subset_pow_right hs.one (by omega))))⟩

end Weiss
end
end

/-! ## Profiles -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K H : Subgroup G} {V C : Set G} {m : ℕ} {J : Type*} {W : J → Set X}

def closeTest (U : Set G) : Set G := insert 1 (U ∪ U⁻¹)

theorem toTest (hu : U.Finite) : Test (closeTest U) := by
  refine ⟨(hu.union hu.inv).insert _, mem_insert _ _,?_⟩
  rintro g (h|h|h)
  · rw [h,inv_one]; exact mem_insert _ _
  · exact .inr (.inr (mem_inv.mpr (by rwa [inv_inv])))
  · exact .inr (.inl (mem_inv.mp h))

theorem close_sub (h : U ⊆ (K : Set G)) : closeTest U ⊆ (K : Set G) := by
  rintro g (e|a|a)
  · rw [e]; exact K.one_mem
  · exact h a
  · change g ∈ K
    simpa only [inv_inv] using K.inv_mem (h (mem_inv.mp a))

theorem subset_close : U ⊆ closeTest U := fun _ h => .inr (.inl h)

theorem Reach.transfer (h : Reach T A x y) (sub : A ⊆ B)
    (ok : ∀ x ∈ A, ∀ y ∈ A, Step T x y → Step U x y) :
    Reach U B x y := by
  induction h with
  | refl hx => exact .refl (sub hx)
  | tail h e hz ih => exact ih.tail (ok _ h.right _ hz e) (sub hz)

theorem Small.transfer (h : Small U B D) (sub : A ⊆ B)
    (ok : ∀ x ∈ A, ∀ y ∈ A, Step T x y → Step U x y) :
    Small T A D := fun x => (h x).sub (fun _ e => Reach.transfer e sub ok)

variable [MeasurableSpace X]

theorem Barrier.transfer (h : Barrier S U D B W) (sub : A ⊆ B)
    (ma : MeasurableSet A) (ok : ∀ x ∈ A, ∀ y ∈ A, Step T x y → Step U x y) :
    Barrier S T D A (fun j => W j ∩ A) := by
  refine ⟨fun j => (h.measurable j).inter ma, fun _ => inter_subset_right,?_,?_⟩
  · intro j
    exact (h.cut j).transfer inter_subset_left (fun x hx y hy => ok x hx.2 y hy.2)
  · apply h.rest.sub Subset.rfl
    intro x hx
    obtain ⟨a,b⟩ := remaining_iff.mp hx
    exact remaining_iff.mpr ⟨sub a,fun j u => b j ⟨u,a⟩⟩

theorem Barrier.restrict (h : Barrier S T D B W) (sub : A ⊆ B) (ma : MeasurableSet A) :
    Barrier S T D A (fun j => W j ∩ A) :=
  h.transfer sub ma (fun _ _ _ _ e => e)

def Possible (S T : Set G) (q : ℕ) (A : Set X) :=
  ∃ d, ∃ W : Fin q → Set X, Barrier S T d A W

theorem Possible.restrict (h : Possible S T m B) (sub : A ⊆ B) (ma : MeasurableSet A) :
    Possible S T m A :=
  let ⟨d,_,hb⟩ := h; ⟨d,_,hb.restrict sub ma⟩

/-- Path labels split as t h, with a finite list of prefixes and
a single finitely generated subgroup independent of the auxiliary exponent. -/
def Factored (L H : Set G) := L * (Subgroup.closure H : Set G)

theorem factor_word (S U : Set G) (hs : S.Finite)
    (hu : U.Finite) (hK : S ⊆ (K : Set G)) (nu : U ⊆ ((Subgroup.normalizer (K : Set G)) : Set G)) :
    ∃ F : Set G, Test F ∧ F ⊆ (K : Set G) ∧
      ∀ L V : Set G, L ⊆ Subgroup.closure S → V ⊆ Factored U S →
      localT L V ⊆ Factored (U*U) F := by
  let C := ⋃ t ∈ (insert 1 (U ∪ U*U)), twist t⁻¹ S
  have fin : C.Finite :=
    ((hu.union (hu.mul hu)).insert _).biUnion fun _ _ => hs.image _
  have ns : insert 1 (U ∪ U*U) ⊆ ((Subgroup.normalizer (K : Set G)) : Set G) :=
    insert_subset (Subgroup.one_mem _) (union_subset nu (sub_mul nu nu))
  have sub : C ⊆ (K : Set G) := by
    intro a h
    obtain ⟨t,ht,u⟩ := mem_iUnion₂.mp h
    exact sub_twist hK (Subgroup.inv_mem _ (ns ht)) u
  refine ⟨closeTest C,toTest fin, close_sub sub,?_⟩
  intro L J hl hj
  have aux (t : G) (ht : t ∈ insert 1 (U ∪ U*U)) (a : G) (ha : a ∈ Subgroup.closure S) :
      t⁻¹ * a * t ∈ Subgroup.closure (closeTest C) := by
    have inc : S ⊆ ((Subgroup.closure (closeTest C)).comap (MulAut.conj t⁻¹).toMonoidHom : Set G) :=
      fun _ h => Subgroup.subset_closure (subset_close
        (mem_iUnion₂.mpr ⟨t,ht,mem_image_of_mem (MulAut.conj t⁻¹) h⟩))
    have w : (MulAut.conj t⁻¹) a ∈ Subgroup.closure (closeTest C) :=
      (Subgroup.closure_le _).mpr inc ha
    simpa only [MulAut.conj_apply,inv_inv] using w
  intro g hg
  obtain ⟨g₁,h₁,z,hz,rfl⟩ := mem_mul.mp hg
  obtain ⟨g₂,h₂,v,hv,rfl⟩ := mem_mul.mp h₁
  obtain ⟨g₃,h₃,y,hy,rfl⟩ := mem_mul.mp h₂
  obtain ⟨x,hx,u,hux,rfl⟩ := mem_mul.mp h₃
  obtain ⟨u,hu',u₁,hu₁,rfl⟩ := mem_mul.mp (hj hux)
  obtain ⟨v,hv',v₁,hv₁,rfl⟩ := mem_mul.mp (hj hv)
  have a := aux (u*v) (.inr (.inr (mul_mem_mul hu' hv'))) x (hl hx)
  have b := aux v (.inr (.inl hv')) (u₁*y) (Subgroup.mul_mem _ hu₁ (hl hy))
  have c := aux 1 (.inl rfl) (v₁*z) (Subgroup.mul_mem _ hv₁ (hl hz))
  exact mem_mul.mpr ⟨u*v,mul_mem_mul hu' hv',_,Subgroup.mul_mem _ (Subgroup.mul_mem _ a b) c,
    by group⟩

end Weiss
namespace Weiss
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {F E C : Set G} {K H : Subgroup G} {q n : ℕ} {J : Type*}
variable [MeasurableSpace X]

def PaletteFor (K : Subgroup G) (U F : Set G) (X : Type*) [MulAction G X]
    [MeasurableSpace X] (n : ℕ) :=
  ∀ E : Set G, E.Finite → E ⊆ (Subgroup.closure F : Set G) →
  ∃ f : X → Fin n, Fibers f ∧ ∃ C : Set G, C.Finite ∧ C ⊆ (K : Set G) ∧
    ∀ t ∈ U, ∀ x y, Step E x (t⁻¹ • y) → f x = f y → Step C x (t • x)

theorem paletteFor [Countable G] [StandardBorelSpace X] [Group.IsNilpotent K] (ha : BorelAction G X)
    (hf : Test F) (sf : F ⊆ (K : Set G))
    (hu : U.Finite) (nu : U ⊆ ((Subgroup.normalizer (K : Set G)) : Set G)) : ∃ n, PaletteFor K U F X n := by
  obtain ⟨e,he⟩ := degree_exists (Group.nilpotencyClass K)
  induction U,hu using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,fun _ _ _ => ⟨fun _ => 0,fun _ => borel_const _,∅,finite_empty,empty_subset _,
      fun _ h => False.elim h⟩⟩
  | @insert t U _ _ ih =>
    obtain ⟨n,h⟩ := ih ((subset_insert _ _).trans nu)
    let m := colors ((4+F.ncard)^e)
    refine ⟨m*n,?_⟩
    intro E hE inc
    obtain ⟨f,hf',C,hc,sc,old⟩ := h E hE inc
    obtain ⟨g,hg,B,hb,sb,new⟩ := nil_palette ha he hf sf (Nat.le_add_right 4 F.ncard)
      (Nat.le_add_left _ _) hE inc (nu (mem_insert t U))
    let i : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
    refine ⟨_,(hg.pair hf').map i,B ∪ C,hb.union hc,union_subset sb sc,?_⟩
    intro v hv x y s u
    have eq := i.injective u
    rcases hv with h|h
    · subst v
      exact (new x y s (congrArg Prod.fst eq)).mono subset_union_left
    · exact (old _ h x y s (congrArg Prod.snd eq)).mono subset_union_right

def Witnessed (V C : Set G) (A : Set X) :=
  ∀ x ∈ A, ∀ t ∈ V, Step C x (t • x)

def avoid (t : G) (C : Set G) : Set X := {x | ¬ Step C x (t • x)}

theorem avoid_meas [Countable G] [StandardBorelSpace X] (ha : BorelAction G X) (t : G) (C : Set G) :
    MeasurableSet (avoid t C : Set X) :=
  ((ha.step C).pull measurable_id (ha t)).not

def replacement (V E C : Set G) := (⋃ t ∈ V, twist t E) * C

theorem replace_fin (hv : U.Finite) (he : E.Finite) (hc : C.Finite) :
    (replacement U E C).Finite :=
  (hv.biUnion fun _ _ => he.image _).mul hc

theorem replace_sub (hu : U ⊆ ((Subgroup.normalizer (K : Set G)) : Set G)) (he : E ⊆ (K : Set G))
    (hc : C ⊆ (K : Set G)) : replacement U E C ⊆ (K : Set G) := by
  refine sub_mul ?_ hc
  intro g hg
  obtain ⟨t,ht,u⟩ := mem_iUnion₂.mp hg
  exact sub_twist he (hu ht) u

omit [MeasurableSpace X] in
theorem replacement_step {t : G} (hu : t ∈ U) (hw : Step C x (t • x))
    (e : Step E x (t⁻¹ • y)) : Step (replacement U E C) x y := by
  have h := e.twist t
  rw [smul_inv_smul] at h
  exact (h.mono (fun _ a => mem_iUnion₂.mpr ⟨t,hu,a⟩)).comp hw

end Weiss
namespace Weiss
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {F V E C : Set G} {K H : Subgroup G} {q n k : ℕ}

def avoids (V E : Set G) (A : Set X) {I : Type*} (f : X → I) :=
  ∀ x ∈ A, ∀ y ∈ A, f x = f y → ∀ t ∈ V, ¬ Step E x (t⁻¹ • y)

def candidates (U T F : Set G) := (U⁻¹ * T) ∩ (Subgroup.closure F : Set G)

theorem candidates_fin (hu : U.Finite) (ht : T.Finite) (F : Set G) :
    (candidates U T F).Finite :=
  (hu.inv.mul ht).subset inter_subset_left

theorem candidate_step (fac : T ⊆ Factored U F) (s : Step T x y) :
    ∃ t ∈ U, Step (candidates U T F) x (t⁻¹ • y) := by
  obtain ⟨g,hg,rfl⟩ := s
  obtain ⟨t,ht,a,ha,eq⟩ := mem_mul.mp (fac hg)
  refine ⟨t,ht,t⁻¹*g,⟨mul_mem_mul (mem_inv.mpr (by rwa [inv_inv])) hg,?_⟩,mul_smul _ _ _⟩
  rwa [← eq,inv_mul_cancel_left]

variable [MeasurableSpace X] [Countable G]

theorem prepare (ha : BorelAction G X) (works : Works H K X q)
    (hs : Test S) (sh : S ⊆ (H : Set G)) (ht : Test T)
    (hu : U.Finite) (nu : U ⊆ ((Subgroup.normalizer (K : Set G)) : Set G))
    (sk : F ⊆ (K : Set G)) (fac : ∀ d : ℕ, localT (localS S d) T ⊆ Factored U F)
    (hc : C.Finite) (sc : C ⊆ (K : Set G)) (V : Set G) (n k : ℕ) :
    ∃ d, ∃ E : Set G, E.Finite ∧ E ⊆ (Subgroup.closure F : Set G) ∧
      ∀ A : Set X, MeasurableSet A → Witnessed (U \ V) C A →
      ∀ f : X → Fin n, Fibers f → avoids V E A f →
        ∃ W : Fin q → Set X, Building S T d {x | x ∈ A ∧ (f x).val < k} W := by
  induction k with
  | zero =>
    refine ⟨1,∅,finite_empty,empty_subset _,?_⟩
    intro A _ _ f _ _
    rw [show {x | x ∈ A ∧ (f x).val < 0} = ∅ by ext; simp]
    exact ⟨_,Building.start _ _⟩
  | succ k ih =>
    obtain ⟨d,L,hL,sL,old⟩ := ih
    let T' := localT (localS S d) T
    let E := candidates U T' F
    have hE := candidates_fin hu ((hs.localS d).localT ht).fin F
    have sE : E ⊆ (Subgroup.closure F : Set G) := inter_subset_right
    have sk' : E ⊆ (K : Set G) := sE.trans (show (Subgroup.closure F : Set G) ⊆ _
      from (Subgroup.closure_le _).mpr sk)
    obtain ⟨b,W,ok⟩ := works _ (hs.localS d) (sub_pow sh _) _
      (toTest (replace_fin hu hE hc)) (close_sub (replace_sub nu sk' sc))
    refine ⟨enlarged (localS S d) T d b,L ∪ E,hL.union hE,union_subset sL sE,?_⟩
    intro A hA know f hf avoid
    let Z := {x | x ∈ A ∧ (f x).val = k}
    have mZ : MeasurableSet Z := hA.inter ((hf.map Fin.val) k)
    obtain ⟨W',built⟩ := old A hA know f hf (fun x hx y hy e t hv bad =>
      avoid x hx y hy e t hv (bad.mono subset_union_left))
    have lift (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (e : Step T' x y) :
        Step (closeTest (replacement U E C)) x y := by
      obtain ⟨t,hu',a⟩ := candidate_step (fac d) e
      have hv : t ∉ V := fun h => avoid x hx.1 y hy.1
        (Fin.ext (hx.2.trans hy.2.symm)) t h (a.mono subset_union_right)
      exact (replacement_step hu' (know x hx.1 t ⟨hu',hv⟩) a).mono subset_close
    have z := built.next ha hs ht (ok.transfer (subset_univ _) mZ lift)
    have eq : {x | x ∈ A ∧ (f x).val < k+1} =
        {x | x ∈ A ∧ (f x).val < k} ∪ Z := by
      ext x
      simp only [mem_ofPred_eq,mem_union,Z]
      rw [← and_or_left]
      exact and_congr_right fun _ => by omega
    rw [eq]
    exact ⟨_,z⟩

variable [StandardBorelSpace X]

theorem profile_step [Group.IsNilpotent K] (ha : BorelAction G X) (works : Works H K X q)
    (hs : Test S) (sh : S ⊆ (H : Set G)) (ht : Test T)
    (hu : U.Finite) (nu : U ⊆ ((Subgroup.normalizer (K : Set G)) : Set G))
    (hf : Test F) (sk : F ⊆ (K : Set G))
    (fac : ∀ d : ℕ, localT (localS S d) T ⊆ Factored U F)
    (hc : C.Finite) (sc : C ⊆ (K : Set G))
    (sv : V ⊆ U) (hA : MeasurableSet A) (known : Witnessed (U \ V) C A) :
    ∃ D : Set G, D.Finite ∧ D ⊆ (K : Set G) ∧
      Possible S T q (A ∩ ⋂ t ∈ V, avoid t D) := by
  obtain ⟨n,pal⟩ := paletteFor ha hf sk (hu.subset sv) (sv.trans nu)
  obtain ⟨d,E,he,se,mk⟩ := prepare ha works hs sh ht hu nu sk fac hc sc V n n
  obtain ⟨f,fib,D,hD,sD,good⟩ := pal E he se
  let L := A ∩ ⋂ t ∈ V, (avoid t D : Set X)
  have mL : MeasurableSet L := hA.inter (MeasurableSet.biInter (hu.subset sv).countable
    (fun _ _ => avoid_meas ha _ _))
  have av : avoids V E L f := by
    intro x hx y _ eq t h a
    exact mem_iInter₂.mp hx.2 t h (good t h x y a eq)
  obtain ⟨W,b⟩ := mk L mL (fun _ h => known _ h.1) f fib av
  have eq : {x | x ∈ L ∧ (f x).val < n} = L := by ext x; exact and_iff_left (f x).isLt
  rw [eq] at b
  exact ⟨D,hD,sD,d,_,b.finish mL⟩

end Weiss
end
end

/-! ## Raise -/

@[expose] public section
noncomputable section
namespace Weiss

open Classical Set

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]
variable {S T U L : Set G} {A B Y : Set X} {x y z : X} {D M : ℕ}

variable {K H : Subgroup G} {F C V : Set G} {q : ℕ}
variable [MeasurableSpace X] [Countable G] [StandardBorelSpace X]

def Appendable (S T : Set G) (q : ℕ) (A : Set X) :=
  ∀ ⦃d B⦄ ⦃W : Fin q → Set X⦄, Building S T d B W →
    ∃ e, ∃ W' : Fin q → Set X, Building S T e (B ∪ A) W'

omit [Countable G] [StandardBorelSpace X] in
theorem Appendable.union (a : Appendable S T q A) (b : Appendable S T q B) :
    Appendable S T q (A ∪ B) := by
  intro _ Y _ h
  obtain ⟨_,_,h₁⟩ := a h
  rw [← union_assoc]
  exact b h₁

omit [Countable G] [StandardBorelSpace X] in
theorem appendable_sets {J : Type*} {U : Set J} {Z : J → Set X} (hu : U.Finite)
    (h : ∀ i ∈ U, Appendable S T q (Z i)) : Appendable S T q (⋃ i ∈ U, Z i) := by
  induction U,hu using Set.Finite.induction_on with
  | empty =>
    intro d A W b
    simp
    exact ⟨d,W,b⟩
  | @insert i U _ _ ih =>
    rw [biUnion_insert]
    exact Appendable.union (h i (mem_insert _ _)) (ih (fun _ k => h _ (.inr k)))

omit [Countable G] [StandardBorelSpace X] in
theorem Building.shrink {W : Fin q → Set X} (h : Building S T D B W) (sub : A ⊆ B) :
    Building S T D A W :=
  ⟨h.measurable,h.cut,h.protect,h.rest.sub Subset.rfl (fun _ h => ⟨sub h.1,h.2⟩)⟩

theorem profile_append [Group.IsNilpotent K] (ha : BorelAction G X) (works : Works H K X q)
    (hs : Test S) (sh : S ⊆ (H : Set G)) (ht : Test T)
    (hu : U.Finite) (nu : U ⊆ ((Subgroup.normalizer (K : Set G)) : Set G))
    (hf : Test F) (sk : F ⊆ (K : Set G))
    (fac : ∀ d i : ℕ, localT (localS (localS S d) i) (localT (localS S d) T) ⊆ Factored U F)
    (hc : C.Finite) (sc : C ⊆ (K : Set G))
    (sv : V ⊆ U) (hA : MeasurableSet A) (known : Witnessed (U \ V) C A) :
    Appendable S T q A := by
  induction bound : V.ncard using Nat.strong_induction_on generalizing V C A with
  | h n ih =>
    intro d B W base
    obtain ⟨D,hD,sD,M,W',step⟩ :=
      profile_step ha works (hs.localS d) (sub_pow sh _) ((hs.localS d).localT ht)
        hu nu hf sk (fac d) hc sc sv hA known
    have b := base.next ha hs ht step
    let Z (t : G) := A \ (avoid t D : Set X)
    have hv := hu.subset sv
    have more (t : G) (htv : t ∈ V) : Appendable S T q (Z t) := by
      have f : V \ {t} ⊂ V :=
        ⟨sdiff_subset,fun k => (k htv).2 (mem_singleton t)⟩
      have lt : (V \ {t}).ncard < n := by rw [← bound]; exact ncard_lt_ncard f hv
      refine ih _ lt (hc.union hD) (union_subset sc sD) (f.1.trans sv)
        (hA.diff (avoid_meas ha t D)) ?_ rfl
      intro x hx y hy
      by_cases e : y = t
      · subst y
        have a : Step D x (t • x) := Classical.byContradiction hx.2
        exact a.mono subset_union_right
      · exact (known x hx.1 y ⟨hy.1,fun v => hy.2 ⟨v,e⟩⟩).mono subset_union_left
    obtain ⟨e,v,g⟩ := appendable_sets hv more b
    refine ⟨e,v,g.shrink ?_⟩
    rintro x (hx|hx)
    · exact .inl (.inl hx)
    by_cases inAll : x ∈ ⋂ t ∈ V, (avoid t D : Set X)
    · exact .inl (.inr ⟨hx,inAll⟩)
    rw [mem_iInter₂] at inAll
    push Not at inAll
    obtain ⟨t,htv,no⟩ := inAll
    exact .inr (mem_iUnion₂.mpr ⟨t,htv,hx,no⟩)

omit [Countable G] in
theorem factor_twice (hs : Test S) (hk : S ⊆ (K : Set G))
    (ht : Test T) (nt : T ⊆ ((Subgroup.normalizer (K : Set G)) : Set G)) :
    ∃ F : Set G, Test F ∧ F ⊆ (K : Set G) ∧
      ∀ d i : ℕ, localT (localS (localS S d) i) (localT (localS S d) T) ⊆
        Factored ((T*T)*(T*T)) F := by
  obtain ⟨D,hd,sd,w⟩ := factor_word S T hs.fin ht.fin hk nt
  have tsub : T ⊆ Factored T S := fun t h =>
    mem_mul.mpr ⟨t,h,1,Subgroup.one_mem _,mul_one _⟩
  let A := D ∪ S
  have a : Subgroup.closure S ≤ Subgroup.closure A :=
    Subgroup.closure_mono subset_union_right
  have b : Subgroup.closure D ≤ Subgroup.closure A :=
    Subgroup.closure_mono subset_union_left
  obtain ⟨F,hf,sf,u⟩ := factor_word A (T*T) (hd.fin.union hs.fin)
    (ht.fin.mul ht.fin) (union_subset sd hk) (sub_mul nt nt)
  refine ⟨F,hf,sf,fun d i => u _ _ ?_ ?_⟩
  · exact sub_pow (fun _ h => a (Test.pow_closure S (d+2) h)) _
  · intro g hg
    obtain ⟨t,ht',y,hy,e⟩ := mem_mul.mp (w _ _ (Test.pow_closure S (d+2)) tsub hg)
    exact mem_mul.mpr ⟨_,ht',_,b hy,e⟩

theorem Works.raise [Group.IsNilpotent K] {R : Subgroup G}
    (works : Works H K X q) (ha : BorelAction G X) (hk : H ≤ K)
    (nr : R ≤ Subgroup.normalizer K) : Works H R X q := by
  intro S hs sh T ht st
  have nt : T ⊆ ((Subgroup.normalizer (K : Set G)) : Set G) := fun _ h => nr (st h)
  obtain ⟨F,hf,sf,w⟩ := factor_twice hs (fun _ h => hk (sh h)) ht nt
  have hu := ht.fin.mul ht.fin
  have p : Appendable S T q (univ : Set X) :=
    profile_append ha works hs sh ht (hu.mul hu) (sub_mul (sub_mul nt nt) (sub_mul nt nt))
      hf sf w finite_empty (empty_subset _) Subset.rfl MeasurableSet.univ
      (fun _ _ _ h => False.elim (h.2 h.1))
  obtain ⟨e,_,z⟩ := p (Building.start _ _)
  rw [empty_union] at z
  exact ⟨e,_,z.finish MeasurableSet.univ⟩

omit [Countable G] in
theorem nil_sub [Group.IsNilpotent K] (hk : H ≤ K) : Group.IsNilpotent H :=
  Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hk)

omit [Countable G] in
theorem normalizer_step {D : Subgroup G} {i : ℕ} (dk : D ≤ K) (h : Upper K i ≤ D) :
    Upper K (i+1) ≤ K ⊓ Subgroup.normalizer D := by
  refine le_inf (upper_sub _ _) (Subgroup.le_normalizer_iff.mpr ?_)
  intro a ha b hb
  have m := D.mul_mem (h (corr_mem ((Upper K _).inv_mem ha) (K.inv_mem (dk hb)))) hb
  simpa only [corr, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using m

theorem Works.ascend [Group.IsNilpotent K] (works : Works H H X q)
    (ha : BorelAction G X) (hk : H ≤ K) : Works H K X q := by
  have claim (i : ℕ) :
      ∃ N : Subgroup G, H ≤ N ∧ N ≤ K ∧ Upper K i ≤ N ∧ Works H N X q := by
    induction i with
    | zero => exact ⟨H,le_rfl,hk,by rw [upper_zero];exact bot_le,works⟩
    | succ i ih =>
      obtain ⟨N,hn,nk,ui,ok⟩ := ih
      let _ : Group.IsNilpotent N := nil_sub nk
      exact ⟨_,le_inf hk (hn.trans N.le_normalizer),inf_le_left,normalizer_step nk ui,
        ok.raise ha hn inf_le_right⟩
  obtain ⟨N,_,nk,u,ok⟩ := claim (Group.nilpotencyClass K)
  rw [upper_full] at u
  rwa [← le_antisymm nk u]

theorem nil_kernel [Group.IsNilpotent K] [K.Normal] (ha : BorelAction G X)
    (hs : Test S) (sub : S ⊆ (K : Set G)) :
    Works (Subgroup.closure S) ⊤ X
      (packingConstant (deg (Group.nilpotencyClass K) S.ncard)+1) := by
  have hk := (Subgroup.closure_le K).mpr sub
  exact ((nil_kernel_base ha hs sub).ascend ha hk).raise ha hk
    (by rw [Subgroup.normalizer_eq_top])

end Weiss
end
end
