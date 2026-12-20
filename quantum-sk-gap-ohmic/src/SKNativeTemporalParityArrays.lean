module
public import SKNativeTemporalCurrentFactors
public import SKNativeTemporalLocalEdge
public import SKNativeTemporalCurrentCount

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ENNReal Classical BigOperators
namespace SKCold.Current
open SKCold.Temporal

def parityCountEquiv : ℕ ≃ Bool×ℕ :=
  {toFun := fun n=>(decide (n%2=1),n/2)
   invFun := fun x=>countFor x.1 x.2
   left_inv := by
     intro n
     dsimp
     by_cases h : n%2=1
     · simp only [h,decide_true,countFor,Bool.toNat_true]
       omega
     · simp only [h,decide_false,countFor,Bool.toNat_false]
       omega
   right_inv := by
     rintro ⟨p,k⟩
     cases p <;> apply Prod.ext <;> simp [countFor]
     omega}

def pairParityEquiv (E : Type) : ((E→ℕ)×(E→ℕ)) ≃ ((E→Bool)×(E→Bool))×(E→ℕ×ℕ) :=
  {toFun := fun p=>((fun e=>(parityCountEquiv (p.1 e)).1,fun e=>(parityCountEquiv (p.2 e)).1),
      fun e=>((parityCountEquiv (p.1 e)).2,(parityCountEquiv (p.2 e)).2))
   invFun := fun p=>(fun e=>countFor (p.1.1 e) (p.2 e).1,
      fun e=>countFor (p.1.2 e) (p.2 e).2)
   left_inv := by
     intro p
     exact Prod.ext (funext fun e=>parityCountEquiv.left_inv (p.1 e))
       (funext fun e=>parityCountEquiv.left_inv (p.2 e))
   right_inv := by
     intro p
     have h₁ (e : E) := parityCountEquiv.right_inv (p.1.1 e,(p.2 e).1)
     have h₂ (e : E) := parityCountEquiv.right_inv (p.1.2 e,(p.2 e).2)
     apply Prod.ext
     · exact Prod.ext (funext fun e=>congrArg Prod.fst (h₁ e))
         (funext fun e=>congrArg Prod.fst (h₂ e))
     · funext e
       change ((parityCountEquiv (countFor (p.1.1 e) (p.2 e).1)).2,
         (parityCountEquiv (countFor (p.1.2 e) (p.2 e).2)).2)=p.2 e
       have h₁e : (parityCountEquiv (countFor (p.1.1 e) (p.2 e).1)).2=(p.2 e).1 :=
         congrArg (fun x : Bool×ℕ=>x.2) (h₁ e)
       have h₂e : (parityCountEquiv (countFor (p.1.2 e) (p.2 e).2)).2=(p.2 e).2 :=
         congrArg (fun x : Bool×ℕ=>x.2) (h₂ e)
       rw [h₁e,h₂e]}

theorem cast_countFor (a : Bool) (n : ℕ) : (countFor a n : Parity)=(a.toNat : Parity) := by
  simp [countFor, Nat.cast_add, Nat.cast_mul, show (2 : Parity)=0 by decide]

variable {E V : Type} [Fintype E] [Fintype V]

def pairFactorR (src dst : E→V) (J : E→ℝ) (A B : V→Parity)
    (p : (E→ℕ)×(E→ℕ)) : ℝ≥0∞ :=
  ENNReal.ofReal (singleWeightR src dst J A p.1)*ENNReal.ofReal (singleWeightR src dst J B p.2)

def allowedPairParities (src dst : E→V) (A B : V→Parity) (q : (E→Bool)×(E→Bool)) : Prop :=
  parity src dst (fun e=>(q.1 e).toNat)=A ∧ parity src dst (fun e=>(q.2 e).toNat)=B

theorem factor_after_parity_split (src dst : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (A B : V→Parity) (q : (E→Bool)×(E→Bool)) (f : E→ℕ×ℕ) :
    pairFactorR src dst J A B ((pairParityEquiv E).symm (q,f)) =
      if allowedPairParities src dst A B q then ∏ e,edgePair (J e) (q.1 e) (q.2 e) (f e) else 0 := by
  unfold pairFactorR
  simp only [singleWeightR,pairParityEquiv,Equiv.coe_fn_symm_mk,cast_countFor]
  unfold allowedPairParities
  by_cases ha : parity src dst (fun e=>(q.1 e).toNat)=A <;>
    by_cases hb : parity src dst (fun e=>(q.2 e).toNat)=B
  · simp only [ha,hb,true_and,if_true,currentW,edgePair,weightFor]
    rw [ENNReal.ofReal_prod_of_nonneg,ENNReal.ofReal_prod_of_nonneg,←Finset.prod_mul_distrib]
    · rfl
    all_goals
      intro e _
      exact div_nonneg (pow_nonneg (hJ e) _) (by positivity)
  · simp [ha,hb]
  · simp [ha,hb]
  · simp [ha,hb]

/-- The true two-current probability of occupying every chosen temporal
edge is at least the product of tanh(J_e)^2, with the actual fixed
source sectors retained. No global law enlargement or edge deletion. -/
theorem pair_source_sector_path_mass (src dst : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e)
    (A B : V→Parity) (Q : Finset E) :
    (∏ e∈Q,ENNReal.ofReal (Real.tanh (J e)^2))*(∑' p,pairFactorR src dst J A B p)≤
      ∑' p : (E→ℕ)×(E→ℕ),if ∀ e∈Q,0<p.1 e+p.2 e then pairFactorR src dst J A B p else 0 := by
  let η (e : E) := ENNReal.ofReal (Real.tanh (J e)^2)
  let F := pairFactorR src dst J A B
  let F₁ : (E→ℕ)×(E→ℕ)→ℝ≥0∞ := fun p=>if ∀ e∈Q,0<p.1 e+p.2 e then F p else 0
  change (∏ e∈Q,η e)*(∑' p,F p)≤∑' p,F₁ p
  rw [←(pairParityEquiv E).symm.tsum_eq F,←(pairParityEquiv E).symm.tsum_eq F₁]
  rw [ENNReal.tsum_prod (f:=fun q f=>F ((pairParityEquiv E).symm (q,f))),
    ENNReal.tsum_prod (f:=fun q f=>F₁ ((pairParityEquiv E).symm (q,f))),
    ←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  let W (f : E→ℕ×ℕ) := ∏ e,edgePair (J e) (q.1 e) (q.2 e) (f e)
  let good (f : E→ℕ×ℕ) := ∀ e∈Q,edgeOpen (q.1 e) (q.2 e) (f e)
  have hsplit (f : E→ℕ×ℕ) : F ((pairParityEquiv E).symm (q,f)) =
      if allowedPairParities src dst A B q then W f else 0 :=
    factor_after_parity_split src dst hJ A B q f
  have heq (f : E→ℕ×ℕ) : F₁ ((pairParityEquiv E).symm (q,f)) =
      if good f then (if allowedPairParities src dst A B q then W f else 0) else 0 := by
    unfold F₁
    rw [hsplit]
    simp only [pairParityEquiv,Equiv.coe_fn_symm_mk,good,edgeOpen]
    by_cases hp : ∀ e∈Q,0<countFor (q.1 e) (f e).1+countFor (q.2 e) (f e).2 <;> simp
  simp only [hsplit,heq]
  by_cases hq : allowedPairParities src dst A B q
  · simp only [if_pos hq]
    exact occupied_product_tsum_lower Q (fun e f=>edgePair (J e) (q.1 e) (q.2 e) f)
      (fun e f=>edgeOpen (q.1 e) (q.2 e) f) η
      (fun e=>edgePair_lt_top (hJ e) _ _) (fun e _=>edgePair_open_lower (hJ e) _ _)
  · simp [hq]

end SKCold.Current
end
#print axioms SKCold.Current.factor_after_parity_split
#print axioms SKCold.Current.pair_source_sector_path_mass
