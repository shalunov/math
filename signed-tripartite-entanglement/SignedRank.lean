module
public import SignedTrade
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! # No negative trade on the exact algebraic span of tested labels
 Neither continuity, a catalysis theorem, nor any convex closure is assumed. -/
open Matrix MREGS Finsupp Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
noncomputable section
namespace Signed
open Certificate

variable {L : Type} {s : L → State} {x y z : Basket L}
    {p q : ℝ} {v : L → ℝ}

lemma Flow.realize (hw : z ∈ tradeCone (Flow s)) :
    ∃ x y, Flow s x y ∧ z = x-y := by
  let P := {z | ∃ x y, Flow s x y ∧ z = x-y}
  have hne : P.Nonempty := ⟨0,0,0,Flow.refl le_rfl,(sub_zero _).symm⟩
  let C := PointedCone.ofConeComb (R:=ℝ) P hne (by
    rintro _ ⟨x,y,h,rfl⟩ _ ⟨x',y',h',rfl⟩ a ha b hb
    exact ⟨_,_,(h.smul ha).add (h'.smul hb),by rw [smul_sub,smul_sub]; abel⟩)
  have hle : tradeCone (Flow s) ≤ C := Submodule.span_le.mpr (by exact fun _ h => h)
  exact hle hw

variable (S : Set L) [DecidablePred (· ∈ S)]

lemma split_stock (a : Counts L) :
    Relabel (stockAt s a)
      ((stockAt s (a.filter (· ∈ S))).join (stockAt s (a.filter (· ∉ S)))) := by
  simpa only [filter_add_filter_not] using stock_add s (a.filter (· ∈ S)) (a.filter (· ∉ S))

lemma stock_priced (ht : ∀ i ∈ S, Certified (s i) p q (v i)) (a : Counts L) :
    Certified (stockAt s (a.filter (· ∈ S))) p q (cost v (a.filter (· ∈ S))) :=
  Certified.stockAt (fun i h => ht i (Finset.mem_filter.mp h).2)

lemma Move.charged (hpq : p.HolderConjugate q)
    (ht : ∀ i ∈ S, Certified (s i) p q (v i)) {a b : Counts L} {e : ℝ}
    (hm : Move s a b e) (he : e ≤ 1/2) :
    beta q * (cost v (b.filter (· ∈ S)) - cost v (a.filter (· ∈ S))) ≤
      cost (fun i => (s i).logdim) (a.filter (· ∉ S)) + Real.log 12 := by
  have h := (split_stock (s:=s) S a).symm.can.exact_left
    ((Can.exact_right hm (split_stock S b).can).exact_right (Can.drop _ _))
  rw [←stock_logdim s]
  exact (stock_priced S ht a).log_bound (stock_priced S ht b) hpq h he

lemma Flow.charged (hpq : p.HolderConjugate q)
    (ht : ∀ i ∈ S, Certified (s i) p q (v i)) (h : Flow s x y) :
    beta q * (linearCombination ℝ v (y.filter (· ∈ S)) -
      linearCombination ℝ v (x.filter (· ∈ S))) ≤
      linearCombination ℝ (fun i => (s i).logdim) (x.filter (· ∉ S)) := by
  obtain ⟨a,b,e,ha,hb,he,hm⟩ := h
  have hx := (ha.filter (· ∈ S)).total v
  have hy := (hb.filter (· ∈ S)).total v
  have hz := (ha.filter (· ∉ S)).total (fun i => (s i).logdim)
  have hz' := hz.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 12))
  rw [add_zero] at hz'
  refine le_of_tendsto_of_tendsto ((hy.sub hx).const_mul _) hz' ?_
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  rw [←sub_div,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right ((hm n).charged S hpq ht hn.le) (Nat.cast_nonneg _)

lemma filter_nn (S : L → Prop) [DecidablePred S] {x : Basket L} (hx : 0 ≤ x) :
    0 ≤ x.filter S := by
  intro i
  rw [Finsupp.zero_apply,filter_apply]
  split
  · exact hx i
  · exact le_rfl

theorem no_arbitrage (hpq : p.HolderConjugate q)
    (ht : ∀ i ∈ S, Certified (s i) p q (v i))
    (hz : z ∈ supported ℝ ℝ S) (hw : z ∈ tradeCone (Flow s)) :
    0 ≤ linearCombination ℝ v z := by
  obtain ⟨x,y,h,rfl⟩ := Flow.realize hw
  let a := x.filter (· ∈ S)
  let b := y.filter (· ∈ S)
  let c := x.filter (· ∉ S)
  have heq : y.filter (· ∉ S) = c := by
    ext i
    by_cases hi : i ∈ S
    · simp [c,filter_apply,hi]
    · have hh := (Finsupp.mem_supported' ℝ _).mp hz i hi
      rw [Finsupp.sub_apply,sub_eq_zero] at hh
      simp [c,filter_apply,hi,hh]
  have hx : a + c = x := filter_add_filter_not _ _
  have hy : b + c = y := by rw [←heq]; exact filter_add_filter_not _ _
  have hab : Flow s (a+c) (b+c) := by rw [hx,hy]; exact h
  have ha : 0 ≤ a := filter_nn _ h.nonneg.1
  have hb : 0 ≤ b := filter_nn _ h.nonneg.2
  have hc : 0 ≤ c := filter_nn _ h.nonneg.1
  have hβ : 0 < beta q := by
    unfold beta
    exact inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by norm_num) hpq.symm.inv_nonneg))
  rw [←hx,←hy,add_sub_add_right_eq_sub,map_sub,sub_nonneg]
  by_contra! hn
  let g := beta q * (linearCombination ℝ v b - linearCombination ℝ v a)
  have hg : 0 < g := mul_pos hβ (sub_pos.mpr hn)
  obtain ⟨m,hm⟩ := exists_nat_gt (linearCombination ℝ (fun i => (s i).logdim) c / g)
  have hlim := (hab.recycle ha hb hc m).charged S hpq ht
  have ht1 : ((m:ℝ) • a + c).filter (· ∈ S) = (m:ℝ) • a := by
    ext i
    by_cases h : i ∈ S <;> simp [a,c,filter_apply,h]
  have ht2 : ((m:ℝ) • b + c).filter (· ∈ S) = (m:ℝ) • b := by
    ext i
    by_cases h : i ∈ S <;> simp [b,c,filter_apply,h]
  have ht3 : ((m:ℝ) • a + c).filter (· ∉ S) = c := by
    ext i
    by_cases h : i ∈ S <;> simp [a,c,filter_apply,h]
  rw [ht1,ht2,ht3,map_smul,map_smul,smul_eq_mul,smul_eq_mul,←mul_sub,mul_left_comm] at hlim
  exact (not_lt_of_ge hlim) ((div_lt_iff₀ hg).mp hm)

end Signed
end

/-! # Linear calibration of reversible equivalences

No teleportation construction is needed for reversible obstructions. This
argument does not claim that the unrestricted extension is monotone on
irreversible channels: for that the order-unit argument applies separately.
-/
open Finsupp
noncomputable section
namespace Signed
variable {L : Type} {s : L → State} {x y z : Basket L}
    {p q : ℝ} {v : L → ℝ}

def reversibleSubspace (C : PointedCone ℝ (Basket L)) : Submodule ℝ (Basket L) where
  carrier := {x | x ∈ C ∧ -x ∈ C}
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨C.add_mem ha hb,by rw [neg_add]; exact C.add_mem ha' hb'⟩
  zero_mem' := ⟨C.zero_mem,by rw [neg_zero]; exact C.zero_mem⟩
  smul_mem' := by
    rintro r x ⟨h₁,h₂⟩
    change _ ∈ C ∧ _ ∈ C
    rcases le_total 0 r with h | h
    · exact ⟨PointedCone.smul_mem C h h₁, by rw [←smul_neg]; exact PointedCone.smul_mem C h h₂⟩
    · have ht := PointedCone.smul_mem C (neg_nonneg.mpr h) h₂
      have hu := PointedCone.smul_mem C (neg_nonneg.mpr h) h₁
      rw [neg_smul,smul_neg,neg_neg] at ht
      rw [neg_smul] at hu
      exact ⟨ht,hu⟩

theorem reciprocal_calibration (S : Set L)
    (hpq : p.HolderConjugate q) (ht : ∀ i ∈ S, Certified (s i) p q (v i)) :
    ∃ E : Basket L →ₗ[ℝ] ℝ, (∀ i ∈ S, E (item i) = v i) ∧
      ∀ x y, Flow s x y → Flow s y x → E x = E y := by
  classical
  let U := supported ℝ ℝ S
  let W := reversibleSubspace (tradeCone (Flow s))
  let f : Basket L →ₗ.[ℝ] ℝ := ⟨U,(linearCombination ℝ v).comp U.subtype⟩
  let g : Basket L →ₗ.[ℝ] ℝ := ⟨W,0⟩
  have hc : ∀ (x : f.domain) (y : g.domain), (x : Basket L) = y → f x = g y := by
    intro x y h
    have hx : (x : Basket L) ∈ U := x.property
    have hy : (x : Basket L) ∈ W := h.symm ▸ (show (y : Basket L) ∈ W from y.property)
    obtain ⟨h₁,h₂⟩ := hy
    have hv := no_arbitrage S hpq ht hx h₁
    have hw := no_arbitrage S hpq ht (U.neg_mem hx) h₂
    rw [map_neg,neg_nonneg] at hw
    exact le_antisymm hw hv
  obtain ⟨E,hE⟩ := (f.sup g hc).toFun.exists_extend
  have h (a : U) (b : W) : E (a.val + b.val) = linearCombination ℝ v a.val := by
    let c : (f.sup g hc).domain := ⟨a.val+b.val, Submodule.add_mem_sup a.property b.property⟩
    have hh := DFunLike.congr_fun hE c
    have h' : E (a.val + b.val) = (f.sup g hc) c := hh
    rw [h', LinearPMap.sup_apply hc a b c rfl]
    change linearCombination ℝ v a.val + (0:ℝ) = _
    rw [add_zero]
  refine ⟨E,?_,?_⟩
  · intro i hi
    have hh := h ⟨item i,single_mem_supported ℝ 1 hi⟩ 0
    simpa [item] using hh
  · intro a b hab hba
    have hw : a-b ∈ W := ⟨trade_mem hab,by rw [neg_sub]; exact trade_mem hba⟩
    have hh := h 0 ⟨a-b,hw⟩
    simpa [sub_eq_zero] using hh

end Signed
end

/-! # All three Bell placements, GHZ and the antisymmetric family -/
open MREGS Finsupp
noncomputable section
namespace Signed

abbrev RankDim := {d : ℕ // 2 ≤ d}
abbrev QuantumDim := {d : ℕ // 3 ≤ d}
inductive Currency
  | ab : RankDim → Currency
  | ac : RankDim → Currency
  | bc : RankDim → Currency
  | ghz : RankDim → Currency

abbrev Labels (K : Type) := QuantumDim ⊕ Currency ⊕ K
variable {K : Type} {p q : ℝ}

def wave {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (X : Mat (A × B) C) (h : hs X = 1) : State where
  X := { A := A, B := B, C := C }
  rho := dm X
  pos := dm_psd _
  norm := (dm_trace _).trans h

lemma dim2 (d : QuantumDim) : 2 ≤ d.val := le_trans (by norm_num : 2 ≤ 3) d.property
lemma dim1 (d : RankDim) : 0 < d.val := lt_of_lt_of_le (by norm_num : 0 < 2) d.property

def antiState (d : QuantumDim) := wave (omega d.val) (omega_norm (dim2 d))
def twoH : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
def Currency.state : Currency → State
  | .ab d => wave (bell d.val) (certAB d.property twoH).normalized
  | .ac d => wave (normalize (AC d.val)) (certAC (dim1 d) twoH).normalized
  | .bc d => wave (normalize (BC d.val)) (certBC (dim1 d) twoH).normalized
  | .ghz d => wave (normalize (GH d.val)) (certGH (dim1 d) twoH).normalized

def Currency.slope : Currency → ℝ
  | .ab d | .ac d | .bc d => Real.log d.val
  | .ghz d => 2 * Real.log d.val

def Currency.offset : Currency → ℝ
  | .ab _ | .ac _ | .bc _ => 0
  | .ghz d => -Real.log d.val

def Currency.price (p : ℝ) (c : Currency) := (c.slope * p + c.offset) / p

lemma Currency.certified (c : Currency) (hpq : p.HolderConjugate q) :
    Certified c.state p q (c.price p) := by
  have h := hpq.ne_zero
  cases c with
  | ab d =>
    refine ⟨bell d.val,rfl,certAB d.property hpq,?_⟩
    change Real.log (certAB d.property hpq).weight = _
    rw [ab_weight]
    simp [price,slope,offset,h]
  | ac d =>
    refine ⟨normalize (AC d.val),rfl,certAC (dim1 d) hpq,?_⟩
    change Real.log (certAC (dim1 d) hpq).weight = _
    rw [ac_weight]
    simp [price,slope,offset,h]
  | bc d =>
    refine ⟨normalize (BC d.val),rfl,certBC (dim1 d) hpq,?_⟩
    change Real.log (certBC (dim1 d) hpq).weight = _
    rw [bc_weight]
    simp [price,slope,offset,h]
  | ghz d =>
    refine ⟨normalize (GH d.val),rfl,certGH (dim1 d) hpq,?_⟩
    change Real.log (certGH (dim1 d) hpq).weight = _
    rw [gh_weight,Real.log_rpow (dims d.property).1,price,slope,offset]
    field_simp
    ring

def market (g : K → State) : Labels K → State
  | .inl d => antiState d
  | .inr (.inl c) => c.state
  | .inr (.inr k) => g k

abbrev specific (d : QuantumDim) : Labels K := .inl d
abbrev liquid (c : Currency) : Labels K := .inr (.inl c)
abbrev other (k : K) : Labels K := .inr (.inr k)

def testing (K : Type) : Set (Labels K) :=
  {i | (∃ d, i = specific d) ∨ (∃ c, i = liquid c)}

def valuation (K : Type) (hpq : p.HolderConjugate q) (hp : p ≤ 2) : Labels K → ℝ
  | .inl d => Real.log (certOmega (dim2 d) hpq hp).weight
  | .inr (.inl c) => c.price p
  | .inr (.inr _) => 0

theorem market_calibrated (g : K → State) (hpq : p.HolderConjugate q) (hp : p ≤ 2) :
    ∃ E : Basket (Labels K) →ₗ[ℝ] ℝ,
      (∀ d, E (item (specific d)) = Real.log (certOmega (dim2 d) hpq hp).weight) ∧
      (∀ c, E (item (liquid c)) = c.price p) ∧
      ∀ x y, Flow (market g) x y → Flow (market g) y x → E x = E y := by
  have ht : ∀ i ∈ testing K, Certified (market g i) p q (valuation K hpq hp i) := by
    rintro _ (⟨d,rfl⟩|⟨c,rfl⟩)
    · exact ⟨omega d.val,rfl,certOmega (dim2 d) hpq hp,rfl⟩
    · exact c.certified hpq
  obtain ⟨E,hE,hR⟩ := reciprocal_calibration (testing K) hpq ht
  exact ⟨E,fun d => hE _ (.inl ⟨d,rfl⟩),fun c => hE _ (.inr ⟨c,rfl⟩),hR⟩

end Signed
end

/-! # No finite catalogue, including signed exchanges and catalytic stock -/
open MREGS Finsupp
noncomputable section
namespace Signed
variable {K I : Type} [Fintype K] [Fintype I]

def liquidBasket (K : Type) (u : Basket Currency) : Basket (Labels K) :=
  ∑ c ∈ u.support, (u c) • item (liquid c)

def otherBasket (v : K → ℝ) : Basket (Labels K) :=
  ∑ k, v k • item (other k)

/-- One net copy of the antisymmetric purification exchanges reversibly for
    arbitrary real amounts of all genuine catalogue resources and currencies.
    The physical input and output rates are nonnegative but can contain the
    same finite-rate catalyst on both sides. Rounding need not be shared. -/
def SignedDeal (g : K → State) (d : QuantumDim) : Prop :=
  ∃ (u : Basket Currency) (v : K → ℝ) (x y : Basket (Labels K)),
    x-y = item (specific d) - (liquidBasket K u + otherBasket v) ∧
    Flow (market g) x y ∧ Flow (market g) y x

omit [Fintype K] in
lemma liquid_affine {p : ℝ} (hp : 1 < p) (E : Basket (Labels K) →ₗ[ℝ] ℝ)
    (h : ∀ c, E (item (liquid c)) = c.price p) (u : Basket Currency) :
    p * E (liquidBasket K u) = linearCombination ℝ Currency.slope u * p +
      linearCombination ℝ Currency.offset u := by
  have hp' : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  rw [liquidBasket,map_sum,linearCombination_apply,linearCombination_apply,Finsupp.sum,
      Finsupp.sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul,h,Currency.price,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp

/-- The number of distinct antisymmetric purifications admitting signed,
    reversible, asymptotically accurate separable contracts cannot exceed
    the number of arbitrary catalogue states. All Bell pairs on all pairs
    of parties and every GHZ rank are free signed currencies in this count. -/
theorem signed_catalogue_rank (g : K → State) (d : I → QuantumDim)
    (hi : Function.Injective d) (hall : ∀ i, SignedDeal g (d i)) :
    Fintype.card I ≤ Fintype.card K := by
  classical
  unfold SignedDeal at hall
  choose u v x y hnet hf hr using hall
  let E (p : ℝ) : Basket (Labels K) →ₗ[ℝ] ℝ :=
    if h : p ∈ Set.Ioo (1:ℝ) 2 then
      (market_calibrated g (Real.HolderConjugate.conjExponent h.1) h.2.le).choose else 0
  let a := fun i => linearCombination ℝ Currency.slope (u i) - alphaSlope (d i).val
  let b := fun i => linearCombination ℝ Currency.offset (u i) - alphaOffset (d i).val
  let G := fun k p => p * E p (item (other k))
  have hd : Function.Injective (fun i => (d i).val) := Subtype.val_injective.comp hi
  refine signature_rank (fun i => (d i).val) (fun i => (d i).property) hd v G a b ?_
  intro p hp i
  have hpq := Real.HolderConjugate.conjExponent hp.1
  have spec : (∀ D, E p (item (specific D)) =
       Real.log (certOmega (dim2 D) hpq hp.2.le).weight) ∧
       (∀ c, E p (item (liquid c)) = c.price p) ∧
       ∀ x y, Flow (market g) x y → Flow (market g) y x → E p x = E p y := by
    unfold E
    rw [dite_eq_left hp]
    exact (market_calibrated g hpq hp.2.le).choose_spec
  obtain ⟨home,hcoin,htrade⟩ := spec
  have ht := congrArg (E p) (hnet i)
  rw [map_sub,map_sub,htrade _ _ (hf i) (hr i),sub_self,eq_comm,sub_eq_zero,map_add] at ht
  have hk : p * E p (otherBasket (v i)) = ∑ k, v i k * G k p := by
    rw [otherBasket,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,smul_eq_mul]
    unfold G
    ring
  have hprice := congrArg (fun t : ℝ => p*t) ht
  rw [home,price_signature,mul_add,liquid_affine hp.1 (E p) hcoin,hk] at hprice
  unfold a b
  linarith only [hprice]

theorem no_finite_signed_catalogue (g : K → State) :
    ¬ ∀ d, SignedDeal g d := by
  intro hall
  let d := fun i : Fin (Fintype.card K + 1) =>
    (⟨i.val+3,by omega⟩ : QuantumDim)
  have hd : Function.Injective d := by
    intro i j h
    exact Fin.ext (Nat.add_right_cancel (congrArg Subtype.val h))
  have h := signed_catalogue_rank g d hd (fun i => hall _)
  rw [Fintype.card_fin] at h
  omega

end Signed
end
