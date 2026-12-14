module
public import SignedPrices
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Algebraic extension from tested signatures to all resources
The cone is the algebraic conic hull of input-minus-output differences.
No limiting closure or choice of topology on the resource space is used.
-/

open Finsupp
noncomputable section
namespace Signed

variable {L : Type*}

abbrev Basket (L : Type*) := L →₀ ℝ
abbrev item (i : L) : Basket L := single i 1
abbrev Trade (L : Type*) := Basket L → Basket L → Prop

def tradeCone (R : Trade L) : PointedCone ℝ (Basket L) :=
  PointedCone.hull ℝ {z | ∃ x y, R x y ∧ z = x - y}

lemma trade_mem {R : Trade L} {x y : Basket L} (h : R x y) :
    x - y ∈ tradeCone R :=
  PointedCone.subset_hull (R := ℝ) ⟨x, y, h, rfl⟩

lemma cone_majorizes {C : PointedCone ℝ (Basket L)} {S : Set L}
    {e : L} (he : e ∈ S)
    (hdis : ∀ i, item i ∈ C)
    (hprep : ∀ i, ∃ n : ℝ, n • item e - item i ∈ C)
    (x : Basket L) :
    ∃ t : supported ℝ ℝ S, (t : Basket L) + x ∈ C := by
  have hu : item e ∈ supported ℝ ℝ S := single_mem_supported ℝ 1 he
  induction x using induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u, hu'⟩ := ha
    obtain ⟨v, hv'⟩ := hb
    refine ⟨u + v, ?_⟩
    change ((u : Basket L) + v) + (a + b) ∈ C
    rw [add_add_add_comm]
    exact C.add_mem hu' hv'
  | single i r =>
    rcases le_total 0 r with hr | hr
    · refine ⟨0, ?_⟩
      simpa [item, smul_single] using PointedCone.smul_mem C hr (hdis i)
    obtain ⟨n, hn⟩ := hprep i
    refine ⟨⟨(-r) • (n • item e), Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hu)⟩, ?_⟩
    have h := PointedCone.smul_mem C (neg_nonneg.mpr hr) hn
    rw [smul_sub, neg_smul r (item i), sub_neg_eq_add] at h
    simpa only [item,smul_single,smul_eq_mul,mul_one] using h

/-- Existence of a normalized additive calibrated value monotone on every feasible
trade.  Its sole quantitative assumption is no negative priced basket in the
tested subspace of the **algebraic** trade cone. -/
theorem extend_prices (R : Trade L) (tensor : L → L → L)
    (S : Set L) (e : L) (he : e ∈ S)
    (hdis : ∀ i, R (item i) 0)
    (hprep : ∀ i, ∃ n : ℝ, R (n • item e) (item i))
    (htensor : ∀ i j, R (item (tensor i j)) (item i + item j) ∧
                        R (item i + item j) (item (tensor i j)))
    (v : L → ℝ) (hnorm : v e = 1)
    (hprice : ∀ z ∈ supported ℝ ℝ S, z ∈ tradeCone R → 0 ≤ linearCombination ℝ v z) :
    ∃ E : L → ℝ, (∀ i ∈ S, E i = v i) ∧ E e = 1 ∧
       (∀ i, 0 ≤ E i) ∧ (∀ i j, E (tensor i j) = E i + E j) ∧
       (∀ x y, R x y → linearCombination ℝ E y ≤ linearCombination ℝ E x) := by
  have hd (i : L) : item i ∈ tradeCone R := by simpa using trade_mem (hdis i)
  have hp (i : L) : ∃ n : ℝ, n • item e - item i ∈ tradeCone R := by
    obtain ⟨n, hn⟩ := hprep i
    exact ⟨n, trade_mem hn⟩
  obtain ⟨f, hf, hf'⟩ := riesz_extension (tradeCone R)
    ⟨supported ℝ ℝ S, (linearCombination ℝ v).comp (supported ℝ ℝ S).subtype⟩
    (fun z hz => hprice z z.property hz) (cone_majorizes he hd hp)
  let E := fun i => f (item i)
  have hall : linearCombination ℝ E = f := by
    ext i
    simp [E, item]
  have hon (i : L) (hi : i ∈ S) : E i = v i := by
    change f (item i) = v i
    have h : f (item i) = linearCombination ℝ v (item i) :=
      hf ⟨item i, single_mem_supported ℝ 1 hi⟩
    simpa [item] using h
  have hm (x y : Basket L) (h : R x y) : f y ≤ f x := by
    have h' := hf' _ (trade_mem h)
    rwa [map_sub, sub_nonneg] at h'
  refine ⟨E, hon, (hon e he).trans hnorm, fun i => hf' _ (hd i), ?_, ?_⟩
  · intro i j
    obtain ⟨h, h'⟩ := htensor i j
    have z := le_antisymm (hm _ _ h') (hm _ _ h)
    rw [map_add] at z
    exact z
  · rw [hall]
    exact hm

end Signed
end

/-! # Separable channels and asymmetric trace-distance witnesses -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

/-- Finite registers of the three laboratories. -/
structure Labs where
  A : Type
  B : Type
  C : Type
  [fA : Fintype A]
  [fB : Fintype B]
  [fC : Fintype C]
  [dA : DecidableEq A]
  [dB : DecidableEq B]
  [dC : DecidableEq C]
attribute [instance] Labs.fA Labs.fB Labs.fC Labs.dA Labs.dB Labs.dC

abbrev Labs.H (X : Labs) := (X.A × X.B) × X.C

structure State where
  X : Labs
  rho : Op X.H
  pos : rho.PosSemidef
  norm : tr rho = 1

variable {X Y Z : Labs}

/-- An arbitrary CPTP map admitting a product Kraus representation. -/
structure Channel (X Y : Labs) where
  J : Type
  [fj : Fintype J]
  K : J → Mat Y.H X.H
  localK : ∀ j, ∃ (R : Mat Y.A X.A) (W : Mat Y.B X.B) (H : Mat Y.C X.C),
    K j = (R ⊗ₖ W) ⊗ₖ H
  tp : TP K
attribute [instance] Channel.fj

namespace Channel

def act (Φ : Channel X Y) (ρ : Op X.H) := operate Φ.K ρ

lemma act_add (Φ : Channel X Y) (ρ σ : Op X.H) :
    Φ.act (ρ+σ) = Φ.act ρ + Φ.act σ := by
  simp only [act,operate,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]

lemma act_le (Φ : Channel X Y) {ρ σ : Op X.H} (h : ρ ≤ σ) :
    Φ.act ρ ≤ Φ.act σ :=
  Finset.sum_le_sum fun i _ => conj_le h (Φ.K i)

lemma act_pos (Φ : Channel X Y) {ρ : Op X.H} (h : ρ.PosSemidef) :
    (Φ.act ρ).PosSemidef :=
  sum_psd _ (fun i => h.mul_mul_conjTranspose_same (Φ.K i))

lemma act_tr (Φ : Channel X Y) (ρ : Op X.H) :
    tr (Φ.act ρ) = tr ρ := Φ.tp.trace ρ

def identity (X : Labs) : Channel X X where
  J := Unit
  K := fun _ => 1
  localK := fun _ => ⟨1,1,1,by rw [one_kronecker_one,one_kronecker_one]⟩
  tp := by simp [TP]

lemma act_identity (ρ : Op X.H) : (identity X).act ρ = ρ := by
  change operate (fun _ : Unit => (1 : Op X.H)) ρ = ρ
  simp [operate]

def comp (Ψ : Channel Y Z) (Φ : Channel X Y) : Channel X Z where
  J := Φ.J × Ψ.J
  K := fun ij => Ψ.K ij.2 * Φ.K ij.1
  localK := by
    rintro ⟨i,j⟩
    obtain ⟨r,w,h,eq⟩ := Φ.localK i
    obtain ⟨r',w',h',eq'⟩ := Ψ.localK j
    refine ⟨r'*r,w'*w,h'*h,?_⟩
    rw [eq,eq',←mul_kronecker_mul,←mul_kronecker_mul]
  tp := by
    unfold TP
    rw [Fintype.sum_prod_type]
    have ht : ∑ j, (Ψ.K j)ᴴ * Ψ.K j = 1 := Ψ.tp
    refine Eq.trans (b:=∑ i, (Φ.K i)ᴴ * Φ.K i) ?_ Φ.tp
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp only [←Matrix.mul_assoc]
    rw [← Matrix.sum_mul,ht,Matrix.one_mul]

lemma act_comp (Ψ : Channel Y Z) (Φ : Channel X Y) (ρ : Op X.H) :
    (Ψ.comp Φ).act ρ = Ψ.act (Φ.act ρ) := by
  change operate (fun ij : Φ.J × Ψ.J => Ψ.K ij.2 * Φ.K ij.1) ρ = operate Ψ.K (operate Φ.K ρ)
  simp only [operate,Fintype.sum_prod_type, Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,Matrix.mul_assoc]
  rw [Finset.sum_comm]

end Channel

/-- There is a separable channel with trace distance at most ε.
 A positive upper correction to the deficit suffices: this is the usual
 variational formula for trace distance on normalized states. -/
def Can (x y : State) (ε : ℝ) : Prop :=
  ∃ (Φ : Channel x.X y.X) (Δ : Op y.X.H), Δ.PosSemidef ∧ tr Δ ≤ ε ∧
    y.rho ≤ Φ.act x.rho + Δ

namespace Can
variable {x y z : State} {ε δ : ℝ}

lemma refl (x : State) : Can x x 0 := by
  refine ⟨Channel.identity x.X,0,PosSemidef.zero,by simp [tr],?_⟩
  rw [Channel.act_identity,add_zero]

lemma nonneg (h : Can x y ε) : 0 ≤ ε := by
  obtain ⟨_,_,hp,ht,_⟩ := h
  exact (tr_pos hp).trans ht

lemma trans (h : Can x y ε) (k : Can y z δ) : Can x z (ε+δ) := by
  obtain ⟨Φ,D,hD,hc,hy⟩ := h
  obtain ⟨Ψ,E,hE,he,hz⟩ := k
  refine ⟨Ψ.comp Φ,Ψ.act D + E,(Ψ.act_pos hD).add hE,?_,?_⟩
  · rw [tr_add,Channel.act_tr]; exact add_le_add hc he
  · rw [Channel.act_comp,←add_assoc,←Channel.act_add]
    exact hz.trans (add_le_add_left (Ψ.act_le hy) _)

lemma exact_left (h : Can x y 0) (k : Can y z ε) : Can x z ε :=
  by simpa only [zero_add] using h.trans k

lemma exact_right (h : Can x y ε) (k : Can y z 0) : Can x z ε :=
  by simpa only [add_zero] using h.trans k

end Can
end Signed
end

/-! # Reindexing, products and physical layout -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

section Matrices
variable {U V W Z J : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  [Fintype J] [DecidableEq U] [DecidableEq W]

omit [DecidableEq U] [DecidableEq W] in
lemma sub_sum (ρ : J → Op U) (e : W ≃ U) :
    (∑ j, ρ j).submatrix e e = ∑ j, (ρ j).submatrix e e := by
  ext
  simp only [submatrix_apply,Matrix.sum_apply]

lemma tp_sub {K : J → Mat V U} (h : TP K) (e : W ≃ U) (f : Z ≃ V) :
    TP (fun j => (K j).submatrix f e) := by
  unfold TP at *
  simp only [conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    ←sub_sum,h,Matrix.submatrix_one_equiv]

lemma op_sub (K : J → Mat V U) (e : W ≃ U) (f : Z ≃ V) (ρ : Op U) :
    operate (fun j => (K j).submatrix f e) (ρ.submatrix e e) =
      (operate K ρ).submatrix f f := by
  simp only [operate,conjTranspose_submatrix,Matrix.submatrix_mul_equiv,sub_sum]

lemma sub_le {ρ σ : Op U} (h : ρ ≤ σ) (e : W ≃ U) :
    ρ.submatrix e e ≤ σ.submatrix e e := by
  apply Matrix.le_iff.mpr
  exact (Matrix.le_iff.mp h).submatrix e
end Matrices

variable {X Y Z : Labs} {x y z : State} {ε δ : ℝ}

def globalMap (a : Y.A ≃ X.A) (b : Y.B ≃ X.B) (c : Y.C ≃ X.C) : Y.H ≃ X.H :=
  (a.prodCongr b).prodCongr c

def Relabel (x y : State) :=
  ∃ (a : y.X.A ≃ x.X.A) (b : y.X.B ≃ x.X.B) (c : y.X.C ≃ x.X.C),
    y.rho = x.rho.submatrix (globalMap a b c) (globalMap a b c)

lemma Relabel.symm (h : Relabel x y) : Relabel y x := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨a.symm,b.symm,c.symm,?_⟩
  let e := globalMap a b c
  change x.rho = y.rho.submatrix e.symm e.symm
  rw [h]
  change x.rho = (x.rho.submatrix e e).submatrix e.symm e.symm
  ext; simp

lemma Relabel.can (h : Relabel x y) : Can x y 0 := by
  obtain ⟨a,b,c,h⟩ := h
  let e := globalMap a b c
  let K := fun _ : Unit => (1 : Op x.X.H)
  have hK : TP K := by simp [K, TP]
  let Φ : Channel x.X y.X := {
    J := Unit
    K := fun j => (K j).submatrix e (Equiv.refl x.X.H)
    localK := by
      intro j
      refine ⟨(1:Op x.X.A).submatrix a id, (1:Op x.X.B).submatrix b id,
        (1:Op x.X.C).submatrix c id,?_⟩
      suffices (1:Op x.X.H) =
          ((1:Op x.X.A) ⊗ₖ (1:Op x.X.B)) ⊗ₖ (1:Op x.X.C) by
        exact congrArg (fun M : Op x.X.H => M.submatrix e (Equiv.refl x.X.H)) this
      rw [one_kronecker_one,one_kronecker_one]
    tp := tp_sub hK (Equiv.refl x.X.H) e
  }
  refine ⟨Φ,0,PosSemidef.zero,by simp [tr],?_⟩
  have hop : Φ.act x.rho = (operate K x.rho).submatrix e e :=
    op_sub K (Equiv.refl x.X.H) e x.rho
  have hid : operate K x.rho = x.rho := by simp [K,operate]
  rw [hop,hid,add_zero,h]

abbrev Labs.join (X Y : Labs) : Labs where
  A := X.A × Y.A
  B := X.B × Y.B
  C := X.C × Y.C

def layout (X Y : Labs) : (X.join Y).H ≃ (X.H × Y.H) where
  toFun x := (((x.1.1.1,x.1.2.1),x.2.1),((x.1.1.2,x.1.2.2),x.2.2))
  invFun y := (((y.1.1.1,y.2.1.1),(y.1.1.2,y.2.1.2)), (y.1.2,y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev State.join (x y : State) : State where
  X := x.X.join y.X
  rho := (x.rho ⊗ₖ y.rho).submatrix (layout x.X y.X) (layout x.X y.X)
  pos := (x.pos.kronecker y.pos).submatrix _
  norm := by rw [tr_sub_eq,tr_kron x.pos.isHermitian y.pos.isHermitian,x.norm,y.norm,mul_one]

lemma State.join_comm (x y : State) : Relabel (x.join y) (y.join x) := by
  refine ⟨Equiv.prodComm y.X.A x.X.A,Equiv.prodComm y.X.B x.X.B,
    Equiv.prodComm y.X.C x.X.C,?_⟩
  ext
  exact mul_comm _ _

end Signed
end

/-! # The same auxiliary state may be passed through unmodified -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {X Y Z : Labs} {x y z : State} {ε δ : ℝ}

def Channel.extend (Φ : Channel X Y) (Z : Labs) : Channel (X.join Z) (Y.join Z) where
  J := Φ.J
  K := fun j => (Φ.K j ⊗ₖ (1:Op Z.H)).submatrix (layout Y Z) (layout X Z)
  localK := by
    intro j
    obtain ⟨R,W,H,hj⟩ := Φ.localK j
    refine ⟨R ⊗ₖ (1:Op Z.A),W ⊗ₖ (1:Op Z.B),H ⊗ₖ (1:Op Z.C),?_⟩
    rw [hj,show (1:Op Z.H) = ((1:Op Z.A) ⊗ₖ (1:Op Z.B)) ⊗ₖ (1:Op Z.C)
      by rw [one_kronecker_one,one_kronecker_one]]
    ext i j
    change (R i.1.1.1 j.1.1.1 * W i.1.2.1 j.1.2.1 * H i.2.1 j.2.1) *
       ((1:Op Z.A) i.1.1.2 j.1.1.2 * (1:Op Z.B) i.1.2.2 j.1.2.2 * (1:Op Z.C) i.2.2 j.2.2) = _
    simp only [kroneckerMap_apply]
    ring
  tp := by
    apply tp_sub (K:=fun j => Φ.K j ⊗ₖ (1:Op Z.H)) _ (layout X Z) (layout Y Z)
    have hk : ∑ j, (Φ.K j)ᴴ * Φ.K j = 1 := Φ.tp
    simp only [TP,conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,
      Matrix.mul_one,←kron_sum_left,hk,one_kronecker_one]

lemma Channel.preserve (Φ : Channel x.X Y) (z : State) :
    (Φ.extend z.X).act (x.join z).rho =
      (Φ.act x.rho ⊗ₖ z.rho).submatrix (layout Y z.X) (layout Y z.X) := by
  refine (op_sub (fun j => Φ.K j ⊗ₖ (1:Op z.X.H)) (layout x.X z.X) (layout Y z.X)
    (x.rho ⊗ₖ z.rho)).trans ?_
  simp only [operate,act,conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,kron_sum_left]

lemma kron_le_first {A B : Type} [Fintype A] [Fintype B]
    {M N : Op A} {D : Op B} (h : M ≤ N) (hd : D.PosSemidef) :
    M ⊗ₖ D ≤ N ⊗ₖ D := by
  apply Matrix.le_iff.mpr
  rw [show N ⊗ₖ D - M ⊗ₖ D = (N-M) ⊗ₖ D by ext; simp [sub_mul]]
  exact (Matrix.le_iff.mp h).kronecker hd

lemma Can.extend (h : Can x y ε) (z : State) : Can (x.join z) (y.join z) ε := by
  obtain ⟨Φ,D,hD,ht,hl⟩ := h
  let e := layout y.X z.X
  refine ⟨Φ.extend z.X, (D ⊗ₖ z.rho).submatrix e e,
    (hD.kronecker z.pos).submatrix _, ?_, ?_⟩
  · rw [tr_sub_eq e,tr_kron hD.isHermitian z.pos.isHermitian,z.norm,mul_one]; exact ht
  · erw [Φ.preserve z]
    have H := sub_le (kron_le_first hl z.pos) e
    rw [add_kronecker,Matrix.submatrix_add] at H
    exact H

lemma Can.extend_left (h : Can x y ε) (z : State) : Can (z.join x) (z.join y) ε :=
  (z.join_comm x).can.exact_left ((h.extend z).exact_right (y.join_comm z).can)

lemma Can.parallel {w : State} (h : Can x y ε) (k : Can z w δ) :
    Can (x.join z) (y.join w) (ε+δ) :=
  (h.extend z).trans (k.extend_left y)

end Signed
end

/-! # Discarding a complete ancillary triplet -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

section Drop
variable {U Z : Type} [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]

def slice (U : Type) [DecidableEq U] (z : Z) : Mat U (U × Z) :=
  (1 : Op (U × Z)).submatrix (fun i => (i,z)) id

lemma slice_tp (U Z : Type) [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z] :
    TP (slice (Z:=Z) U) := by
  unfold TP
  ext ⟨u,v⟩ ⟨i,j⟩
  simp only [slice, Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    submatrix_apply,one_apply,id_eq,apply_ite star,star_one,star_zero,
    Prod.mk.injEq,ite_and,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero]
  simp [eq_comm]

lemma slice_action {ρ : Op U} {σ : Op Z} (hs : σ.PosSemidef) (ht : tr σ = 1) :
    operate (slice U) (ρ ⊗ₖ σ) = ρ := by
  have hh : ∑ z, σ z z = 1 := by
    change trace σ = 1
    rw [trace_pos_re hs,ht,Complex.ofReal_one]
  ext i j
  simp only [operate,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,slice,submatrix_apply,one_apply,id_eq,apply_ite star,star_one,star_zero,
    Prod.mk.injEq,ite_and,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    kroneckerMap_apply]
  simp [←Finset.mul_sum,hh]
end Drop

def Channel.drop (X Z : Labs) : Channel (X.join Z) X where
  J := Z.H
  K := fun j => (slice X.H j).submatrix (Equiv.refl X.H) (layout X Z)
  localK := by
    rintro ⟨⟨i,j⟩,k⟩
    refine ⟨slice X.A i, slice X.B j, slice X.C k,?_⟩
    ext ⟨⟨a,b⟩,c⟩ ⟨⟨⟨u,v⟩,⟨s,t⟩⟩,⟨w,l⟩⟩
    simp [slice,layout, Matrix.one_apply,Prod.ext_iff,ite_and,ite_mul]
    split_ifs <;> simp_all
  tp := tp_sub (slice_tp X.H Z.H) (layout X Z) (Equiv.refl _)

lemma Can.drop (x z : State) : Can (x.join z) x 0 := by
  refine ⟨Channel.drop x.X z.X,0,PosSemidef.zero,by simp [tr],?_⟩
  have hh := op_sub (slice (Z:=z.X.H) x.X.H) (layout x.X z.X)
    (Equiv.refl x.X.H) (x.rho ⊗ₖ z.rho)
  rw [slice_action z.pos z.norm] at hh
  have ht : (Channel.drop x.X z.X).act (x.join z).rho = x.rho := hh
  rw [ht,add_zero]

end Signed
end

/-! # Operational score inequality in the bundled channel language -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {x y z : State} {ε p q u v : ℝ}

/-- A tested state comes with an exact choice of physical coordinates and price. -/
def Certified (x : State) (p q u : ℝ) : Prop :=
  ∃ X : Mat (x.X.A × x.X.B) x.X.C, x.rho = dm X ∧
    ∃ S : Certificate X p q, Real.log S.weight = u

lemma State.dimension_pos (s : State) : 0 < vol s.X.H := by
  have he : tr s.rho ≤ tr (1 : Op s.X.H) := tr_mono
    (by simpa [s.norm] using le_trace s.pos)
  rw [s.norm,tr_one] at he
  exact lt_of_lt_of_le zero_lt_one he

def State.logdim (s : State) := Real.log (vol s.X.H)

lemma Channel.unpack (Φ : Channel (x.join z).X y.X) :
    ∃ (R : Φ.J → Mat y.X.A (x.X.A × z.X.A)) (W : Φ.J → Mat y.X.B (x.X.B × z.X.B))
      (H : Φ.J → Mat y.X.C (x.X.C × z.X.C)), TP (extendedK R W H) ∧
      Φ.act (x.join z).rho = operate (extendedK R W H) (x.rho ⊗ₖ z.rho) := by
  choose R W H he using Φ.localK
  refine ⟨R,W,H,?_,?_⟩
  · have h := tp_sub Φ.tp (layout x.X z.X).symm (Equiv.refl y.X.H)
    simp only [he] at h
    exact h
  · have h := op_sub Φ.K (layout x.X z.X).symm (Equiv.refl y.X.H) (x.join z).rho
    have hr : (x.join z).rho.submatrix (layout x.X z.X).symm (layout x.X z.X).symm =
        x.rho ⊗ₖ z.rho := by
      change ((x.rho ⊗ₖ z.rho).submatrix (layout x.X z.X) (layout x.X z.X)).submatrix
        (layout x.X z.X).symm (layout x.X z.X).symm = _
      ext; simp
    rw [hr] at h
    conv_lhs at h => simp only [he]
    exact h.symm

lemma Certified.score (hx : Certified x p q u) (hy : Certified y p q v)
    (hpq : p.HolderConjugate q) (h : Can (x.join z) y ε) :
    1 - ε ≤ vol z.X.H * (6 * Real.exp ((u-v) * Certificate.beta q)) := by
  obtain ⟨X,hx,S,rfl⟩ := hx
  obtain ⟨Y,hy,T,rfl⟩ := hy
  obtain ⟨Φ,D,hD,ht,hl⟩ := h
  obtain ⟨R,W,H,htp,ho⟩ := Φ.unpack
  have hbound := S.assisted_price T hpq (vol z.X.H) z.X.A z.X.B z.X.C le_rfl
    z.rho z.pos z.norm Φ.J R W H htp
  rw [←hx,←hy,←ho, Real.rpow_def_of_pos (div_pos S.weight_pos T.weight_pos),
      Real.log_div S.weight_pos.ne' T.weight_pos.ne'] at hbound
  have hproj : tr (y.rho * y.rho) = 1 := by
    have h1 : tr (y.rho * y.rho) = tr y.rho ^ 2 := by
      rw [hy]
      simpa only [dm,Matrix.mul_one] using rank_one_tr (ket Y) 1 Matrix.isHermitian_one
    rw [h1,y.norm,one_pow]
  have htr := tr_mul_mono hl y.pos
  rw [hproj,Matrix.mul_add,tr_add] at htr
  have hD' := tr_mul_mono (le_trace hD) y.pos
  rw [Matrix.mul_smul,Matrix.mul_one,tr_smul,y.norm,mul_one] at hD'
  linarith only [htr,hD',ht,hbound]

lemma Certified.log_bound (hx : Certified x p q u) (hy : Certified y p q v)
    (hpq : p.HolderConjugate q) (h : Can (x.join z) y ε) (he : ε ≤ 1/2) :
    Certificate.beta q * (v-u) ≤ z.logdim + Real.log 12 := by
  have hz := z.dimension_pos
  have h1 : 1 ≤ vol z.X.H * 12 * Real.exp ((u-v) * Certificate.beta q) := by
    linarith only [he, hx.score hy hpq h]
  have h2 := Real.log_le_log zero_lt_one h1
  rw [Real.log_one,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
      Real.log_mul hz.ne' (by norm_num)] at h2
  unfold State.logdim
  linarith only [h2]

end Signed
end

/-! # Arbitrary heterogeneous products of mixed tripartite states -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev layoutAll (s : I → State) : Labs where
  A := Ax (fun i => (s i).X.A)
  B := Ax (fun i => (s i).X.B)
  C := Ax (fun i => (s i).X.C)

def pack (s : I → State) : (layoutAll s).H ≃ Ax (fun i => (s i).X.H) where
  toFun x i := ((x.1.1 i,x.1.2 i),x.2 i)
  invFun x := ((fun i => (x i).1.1,fun i => (x i).1.2),fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev block (s : I → State) : State where
  X := layoutAll s
  rho := (kron (fun i => (s i).rho)).submatrix (pack s) (pack s)
  pos := (kron_pos (fun i => (s i).pos)).submatrix _
  norm := by
    rw [tr_sub_eq,tr,kron_trace]
    simp_rw [fun i => trace_pos_re (s i).pos, State.norm]
    simp

lemma block_apply (s : I → State) (x y : (layoutAll s).H) :
    (block s).rho x y = ∏ i, (s i).rho ((x.1.1 i,x.1.2 i),x.2 i)
      ((y.1.1 i,y.1.2 i),y.2 i) := rfl

lemma block_logdim (s : I → State) :
    (block s).logdim = ∑ i, (s i).logdim := by
  have hv : vol (block s).X.H = ∏ i, vol (s i).X.H := by
    refine Eq.trans (b:=vol (Ax (fun i => (s i).X.H))) ?_ (Certificate.vol_ax _)
    unfold vol
    exact congrArg Nat.cast (Fintype.card_congr (pack s))
  rw [State.logdim,hv,Real.log_prod (fun i _ => (s i).dimension_pos.ne')]
  rfl

lemma Certified.block {s : I → State} {p q : ℝ} {u : I → ℝ}
    (h : ∀ i, Certified (s i) p q (u i)) :
    Certified (Signed.block s) p q (∑ i, u i) := by
  choose X hX S hs using h
  refine ⟨tk X,?_, Certificate.combine S,?_⟩
  · change (kron (fun i => (s i).rho)).submatrix (pack s) (pack s) = dm (tk X)
    simp_rw [hX]
    ext x y
    simp only [submatrix_apply,kron,of_apply,dm,Matrix.mul_apply, Fintype.sum_unique,
      conjTranspose_apply,ket,tk,Finset.prod_mul_distrib,star_prod]
    rfl
  · rw [Certificate.weight_combine,Real.log_prod (fun i _ => (S i).weight_pos.ne')]
    simp only [hs]

end Signed
end

/-! # Exact integer stocks and relabelling into separate blocks -/
open Matrix MREGS Finsupp
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed
variable {L : Type}

abbrev Counts (L : Type) := L →₀ ℕ

abbrev Slot (a : Counts L) := Σ i, Fin (a i)

def slotEquiv (a : Counts L) : Slot a ≃ (Σ i : a.support, Fin (a i.val)) where
  toFun x := ⟨⟨x.1,Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) x.2.isLt))⟩,x.2⟩
  invFun x := ⟨x.1.val,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (a : Counts L) : Fintype (Slot a) :=
  Fintype.ofEquiv _ (slotEquiv a).symm
instance (a : Counts L) : DecidableEq (Slot a) := Classical.typeDecidableEq _

def cost (u : L → ℝ) (a : Counts L) := a.sum (fun i n => (n:ℝ) * u i)

lemma sum_slots (a : Counts L) (u : L → ℝ) : ∑ x : Slot a, u x.1 = cost u a := by
  change _ = ∑ i ∈ a.support, (a i:ℝ) * u i
  refine Eq.trans (b:= ∑ x : Σ i : a.support, Fin (a i.val), u x.1.val) ?_ ?_
  · exact Fintype.sum_equiv (slotEquiv a) (fun x => u x.1) (fun x => u x.1.val) (fun _ => rfl)
  · rw [Fintype.sum_sigma]
    simp
    exact Finset.sum_attach a.support (fun i => (a i:ℝ) * u i)

abbrev stockAt (s : L → State) (a : Counts L) := block (fun x : Slot a => s x.1)

lemma Certified.stockAt {s : L → State} {p q : ℝ} {v : L → ℝ} {a : Counts L}
    (h : ∀ i ∈ a.support, Certified (s i) p q (v i)) :
    Certified (Signed.stockAt s a) p q (cost v a) := by
  rw [←sum_slots]
  exact Certified.block (fun x => h _ (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) x.2.isLt))))

lemma stock_logdim (s : L → State) (a : Counts L) :
    (stockAt s a).logdim = cost (fun i => (s i).logdim) a := by
  rw [stockAt,block_logdim]
  exact sum_slots a (fun i => (s i).logdim)


@[simp] lemma split_left {m n : ℕ} (i : Fin m) :
    finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i :=
  finSumFinEquiv.symm_apply_apply (Sum.inl i : Fin m ⊕ Fin n)

@[simp] lemma split_right {m n : ℕ} (i : Fin n) :
    finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i :=
  finSumFinEquiv.symm_apply_apply (Sum.inr i : Fin m ⊕ Fin n)

def disjoin (a b : Counts L) : Slot (a+b) ≃ Slot a ⊕ Slot b where
  toFun x := Sum.map (fun i => ⟨x.1,i⟩) (fun j => ⟨x.1,j⟩)
    (finSumFinEquiv.symm x.2)
  invFun := Sum.elim (fun i => ⟨i.1,finSumFinEquiv (Sum.inl i.2)⟩)
    (fun j => ⟨j.1,finSumFinEquiv (Sum.inr j.2)⟩)
  left_inv := by
    rintro ⟨k,i⟩
    change Fin (a k + b k) at i
    obtain ⟨(j|j),rfl⟩ := finSumFinEquiv.surjective i <;> simp <;> rfl
  right_inv := by
    rintro (⟨k,i⟩|⟨k,i⟩)
    · change Sum.map (fun u => (⟨k,u⟩ : Slot a)) (fun u => (⟨k,u⟩ : Slot b))
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
      rw [Equiv.symm_apply_apply]; rfl
    · change Sum.map (fun u => (⟨k,u⟩ : Slot a)) (fun u => (⟨k,u⟩ : Slot b))
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
      rw [Equiv.symm_apply_apply]; rfl

def joinReg (a b : Counts L) (U : L → Type) :
    ((i : Slot a) → U i.1) × ((i : Slot b) → U i.1) ≃ ((i : Slot (a+b)) → U i.1) where
  toFun p x := Sum.elim (fun i => p.1 ⟨x.1,i⟩) (fun i => p.2 ⟨x.1,i⟩)
    (finSumFinEquiv.symm x.2)
  invFun r := (fun i => r ⟨i.1,finSumFinEquiv (Sum.inl i.2)⟩,
      fun i => r ⟨i.1,finSumFinEquiv (Sum.inr i.2)⟩)
  left_inv := by intro p; simp
  right_inv := by
    intro r; funext x
    rcases x with ⟨k,i⟩
    change Fin (a k + b k) at i
    obtain ⟨(j|j),rfl⟩ := finSumFinEquiv.surjective i <;> simp

lemma joinReg_left (a b : Counts L) (U : L → Type)
    (v : ((i : Slot a) → U i.1) × ((i : Slot b) → U i.1)) (i : Slot a) :
    joinReg a b U v ((disjoin a b).symm (Sum.inl i)) = v.1 i :=
  congrArg (fun w => w.1 i) ((joinReg a b U).symm_apply_apply v)

lemma joinReg_right (a b : Counts L) (U : L → Type)
    (v : ((i : Slot a) → U i.1) × ((i : Slot b) → U i.1)) (i : Slot b) :
    joinReg a b U v ((disjoin a b).symm (Sum.inr i)) = v.2 i :=
  congrArg (fun w => w.2 i) ((joinReg a b U).symm_apply_apply v)

lemma slot_prod (a b : Counts L) (f : Slot (a+b) → ℂ) :
    ∏ i, f i = (∏ i : Slot a, f ((disjoin a b).symm (Sum.inl i))) *
                (∏ j : Slot b, f ((disjoin a b).symm (Sum.inr j))) := by
  refine Eq.trans (b:=∏ j : Slot a ⊕ Slot b, f ((disjoin a b).symm j)) ?_ ?_
  · exact (Fintype.prod_equiv (disjoin a b).symm _ _ (fun _ => rfl)).symm
  · rw [Fintype.prod_sum_type]

lemma stock_add (s : L → State) (a b : Counts L) :
    Relabel (stockAt s (a+b)) ((stockAt s a).join (stockAt s b)) := by
  let A := fun i => (s i).X.A
  let B := fun i => (s i).X.B
  let C := fun i => (s i).X.C
  refine ⟨joinReg a b A, joinReg a b B, joinReg a b C, ?_⟩
  ext x y
  simp only [State.join,stockAt,Matrix.submatrix_apply,kroneckerMap_apply,block, kron,of_apply]
  rw [slot_prod a b]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro i _ <;>
    simp only [layout,globalMap,pack,Equiv.coe_fn_mk,Equiv.prodCongr_apply,Prod.map,joinReg_left,joinReg_right] <;> rfl

end Signed
end

/-! # Asymptotically faithful integer implementations of real rate portfolios -/
open Matrix MREGS Finsupp Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
noncomputable section
namespace Signed
variable {L : Type}

/-- Independent integer choices in each conversion, with a fixed finite set of
    labels. No rationality and no bound on the rounding errors is necessary. -/
structure Tracks (a : ℕ → Counts L) (x : Basket L) : Prop where
  bounded : ∃ s : Finset L, ∀ n, (a n).support ⊆ s
  converges : ∀ i, Tendsto (fun n => (a n i:ℝ) / n) atTop (𝓝 (x i))

namespace Tracks
variable {x y : Basket L} {a b : ℕ → Counts L}

lemma nonneg (h : Tracks a x) : 0 ≤ x := by
  intro i
  exact ge_of_tendsto' (h.converges i) (fun n => by positivity)

lemma total (h : Tracks a x) (u : L → ℝ) :
    Tendsto (fun n => cost u (a n) / n) atTop (𝓝 (linearCombination ℝ u x)) := by
  classical
  obtain ⟨s,hs⟩ := h.bounded
  let t := s ∪ x.support
  have hh := tendsto_finsetSum t (fun i _ => (h.converges i).mul_const (u i))
  rw [linearCombination_apply,Finsupp.sum_of_support_subset x
    (show x.support ⊆ t from Finset.subset_union_right) _ (by simp)]
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [cost,Finsupp.sum_of_support_subset _ ((hs n).trans (show s ⊆ t from
    Finset.subset_union_left)) _ (by simp),Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

lemma add (ha : Tracks a x) (hb : Tracks b y) :
    Tracks (fun n => a n + b n) (x+y) := by
  classical
  obtain ⟨s,hs⟩ := ha.bounded
  obtain ⟨t,ht⟩ := hb.bounded
  refine ⟨⟨s ∪ t, fun n => support_add.trans (Finset.union_subset_union (hs n) (ht n))⟩,?_⟩
  intro i
  simpa only [Finsupp.add_apply,Nat.cast_add,add_div] using
    (ha.converges i).add (hb.converges i)

lemma filter (ha : Tracks a x) (S : L → Prop) [DecidablePred S] :
    Tracks (fun n => (a n).filter S) (x.filter S) := by
  obtain ⟨s,hs⟩ := ha.bounded
  refine ⟨⟨s,fun n => (Finset.filter_subset _ _).trans (hs n)⟩,?_⟩
  intro i
  by_cases hi : S i
  · simpa [filter_apply,hi] using ha.converges i
  · simp [filter_apply,hi]

lemma balance (ha : Tracks a x) (hb : Tracks b x) :
    Tracks (fun n => a n - b n) 0 := by
  obtain ⟨s,hs⟩ := ha.bounded
  refine ⟨⟨s,fun n => Finsupp.support_tsub.trans (hs n)⟩,?_⟩
  intro i
  have h := ((ha.converges i).sub (hb.converges i)).abs
  rw [sub_self,abs_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => by simp only [Finsupp.zero_apply]; positivity) ?_
  intro n
  dsimp only
  by_cases hle : b n i ≤ a n i
  · rw [tsub_apply,Nat.cast_sub hle, sub_div]
    exact le_abs_self _
  rw [tsub_apply,Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero,zero_div]
  exact abs_nonneg _

lemma rescale (ha : Tracks a x) {r : ℝ} (hr : 0 < r) :
    Tracks (fun n : ℕ => a ⌊r*n⌋₊) (r • x) := by
  obtain ⟨s,hs⟩ := ha.bounded
  refine ⟨⟨s,fun n => hs _⟩,?_⟩
  intro i
  have hu := tendsto_nat_floor_mul_atTop r hr
  have ht := ((tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop).mul
    ((ha.converges i).comp hu)
  rw [Finsupp.smul_apply,smul_eq_mul]
  refine ht.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
  have hv : (⌊r*n⌋₊:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp_apply]
  field_simp

def round (x : Basket L) (n : ℕ) : Counts L :=
  x.mapRange (fun r : ℝ => ⌊r*n⌋₊) (by simp)

lemma rounded (h : 0 ≤ x) : Tracks (round x) x := by
  refine ⟨⟨x.support,fun n => by unfold round; apply support_mapRange⟩,?_⟩
  intro i
  have hi : 0 ≤ x i := h i
  exact (tendsto_nat_floor_mul_div_atTop hi).comp tendsto_natCast_atTop_atTop

end Tracks
end Signed
end

/-! # Composition and genuine reuse of returned stock -/
open Matrix MREGS Finsupp Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology
noncomputable section
namespace Signed
variable {L : Type} {s : L → State} {x y z w : Basket L}

def Move (s : L → State) (a b : Counts L) (e : ℝ) :=
  Can (stockAt s a) (stockAt s b) e

lemma Move.add {a b c d : Counts L} {e f : ℝ}
    (h : Move s a b e) (k : Move s c d f) : Move s (a+c) (b+d) (e+f) :=
  (stock_add s a c).can.exact_left ((Can.parallel h k).exact_right (stock_add s b d).symm.can)

lemma Move.extend {a b : Counts L} {e : ℝ}
    (h : Move s a b e) (u : Counts L) : Move s (a+u) (b+u) e := by
  simpa only [add_zero] using h.add (show Move s u u 0 from Can.refl _)

lemma Move.compose {a b c d : Counts L} {e f : ℝ}
    (h : Move s a b e) (k : Move s c d f) :
    Move s (a+(c-b)) (d+(b-c)) (e+f) := by
  have hh := h.extend (c-b)
  have hk := k.extend (b-c)
  have hid : b + (c-b) = c + (b-c) := by
    ext i
    simp only [Finsupp.add_apply,Finsupp.tsub_apply]
    omega
  rw [hid] at hh
  exact Can.trans hh hk

/-- All-block asymptotic separable conversion of signed resource portfolios.
    Integer bookkeeping and the trace-error witnesses need not agree across
    protocols; all such mismatches disappear at the level of rates. -/
def Flow (s : L → State) (x y : Basket L) : Prop :=
  ∃ (a b : ℕ → Counts L) (e : ℕ → ℝ), Tracks a x ∧ Tracks b y ∧
    Tendsto e atTop (𝓝 0) ∧ ∀ n, Move s (a n) (b n) (e n)

namespace Flow

lemma nonneg (h : Flow s x y) : 0 ≤ x ∧ 0 ≤ y := by
  obtain ⟨_,_,_,hx,hy,_⟩ := h
  exact ⟨hx.nonneg,hy.nonneg⟩

lemma refl (hx : 0 ≤ x) : Flow s x x :=
  ⟨Tracks.round x,Tracks.round x,fun _ => 0,Tracks.rounded hx,Tracks.rounded hx,
   tendsto_const_nhds,fun n => Can.refl _⟩

lemma add (h : Flow s x y) (k : Flow s z w) : Flow s (x+z) (y+w) := by
  obtain ⟨a,b,e,ha,hb,he,hm⟩ := h
  obtain ⟨c,d,f,hc,hd,hf,hn⟩ := k
  refine ⟨_,_,fun n => e n + f n,ha.add hc,hb.add hd,?_,fun n => (hm n).add (hn n)⟩
  simpa using he.add hf

lemma trans (h : Flow s x y) (k : Flow s y z) : Flow s x z := by
  obtain ⟨a,b,e,ha,hb,he,hm⟩ := h
  obtain ⟨c,d,f,hc,hd,hf,hn⟩ := k
  refine ⟨_,_,fun n => e n + f n,?_,?_,?_,fun n => (hm n).compose (hn n)⟩
  · simpa only [add_zero] using ha.add (hc.balance hb)
  · simpa only [add_zero] using hd.add (hb.balance hc)
  · simpa using he.add hf

lemma smul (h : Flow s x y) {r : ℝ} (hr : 0 ≤ r) : Flow s (r • x) (r • y) := by
  rcases hr.eq_or_lt with hr|hr
  · rw [←hr, zero_smul,zero_smul]
    exact refl le_rfl
  obtain ⟨a,b,e,ha,hb,he,hm⟩ := h
  exact ⟨_,_,_,ha.rescale hr,hb.rescale hr,he.comp (tendsto_nat_floor_mul_atTop r hr),
    fun n => hm _⟩

lemma recycle (h : Flow s (x+z) (y+z)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (m : ℕ) :
    Flow s ((m:ℝ) • x + z) ((m:ℝ) • y + z) := by
  induction m with
  | zero => simpa using (refl (s:=s) hz)
  | succ m ih =>
    have h₁ := ih.add (refl hx)
    have h₂ := h.add (refl (show 0 ≤ (m:ℝ) • y from smul_nonneg (by positivity) hy))
    rw [Nat.cast_succ,add_smul,add_smul,one_smul,one_smul]
    refine trans (y:= (m:ℝ) • y + z + x) ?_ ?_
    · convert h₁ using 1 <;> abel
    · convert h₂ using 1 <;> abel

end Flow
end Signed
end
