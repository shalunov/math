import IU642MarkerFusion

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

/-- Cumulative quantities are stored with the common denominator n!.
This preorder allows a uniformly bounded additive excess. -/
def Bdd (a b : Fn M) := ∃ k : N M, ∀ n, a n ≤ b n + k * fac n
def more (a b : Fn M) : Fn M := fun n => a n + b n
def timesBy (k : N M) (a : Fn M) : Fn M := fun n => k * a n
def Null (M : Model.{u}) : Fn M := fun _ => 0
def Large (a : Fn M) := ¬ Bdd a (Null M)

infixl:65 " ⊹ " => more
infixr:70 " ⊙ " => timesBy
infix:50 " ≼ₕ " => Bdd

variable {a b c d : Fn M}

theorem bdd_of (h : ∀ n, a n ≤ b n) : a ≼ₕ b :=
  ⟨0,fun _n => ll (h _) (leP _ _)⟩
theorem br (a : Fn M) : a ≼ₕ a := bdd_of (fun _ => refl _)
theorem Bdd.chain (h : a ≼ₕ b) (g : b ≼ₕ c) : a ≼ₕ c := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,q⟩ := g
  refine ⟨l+k,fun n => ?_⟩
  rw [add_mul,← add_assoc]
  exact ll (p n) (monoL _ (q n))
theorem Bdd.add (h : a ≼ₕ b) (g : c ≼ₕ d) : (a ⊹ c) ≼ₕ (b ⊹ d) := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,q⟩ := g
  refine ⟨k+l,fun n => ?_⟩
  rw [more,more,add_mul,add_add_add_comm]
  exact add_le_add (p n) (q n)
theorem Bdd.scale (h : a ≼ₕ b) (k : N M) : (k ⊙ a) ≼ₕ (k ⊙ b) := by
  obtain ⟨l,q⟩ := h
  refine ⟨k*l,fun n => ?_⟩
  rw [timesBy,timesBy,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (q n) (zle _)

theorem finiteBdd {a : Fn M} : Bdd a (Null M) ↔ ∃ K, ∀ n, a n ≤ K * fac n := by
  simp only [Bdd,Null,zero_add]
theorem massLarge {x y : Real M} : Large (num x y) ↔ ¬ Harm x y := by
  rw [Large,finiteBdd]; rfl

theorem Large.up (h : Large a) (g : a ≼ₕ b) : Large b := fun k => h (g.chain k)
theorem Large.scale (h : Large a) {k : N M} (u : 0 < k) : Large (k ⊙ a) := by
  apply h.up
  apply bdd_of
  intro n
  have z : 1 ≤ k := Sle.mpr u
  simpa only [one_mul,mulDef,timesBy] using mulMono z (a n)
theorem Large.descaled {k : N M} (h : Large (k ⊙ a)) : Large a := by
  intro g
  apply h
  exact (g.scale k).chain (bdd_of (by intro n; simp [timesBy,Null]))

theorem Large.compare (h : Large a) {k l : N M} (g : (k ⊙ a) ≼ₕ (l ⊙ a)) : k ≤ l := by
  rcases total k l with u|u
  · exact u
  obtain ⟨b,t⟩ := g
  exfalso; apply h
  apply finiteBdd.mpr
  refine ⟨b,fun n => ?_⟩
  have e := ll (mulMono (Sle.mpr u) (a n)) (t n)
  rw [mulDef,← addOne,add_mul,one_mul,timesBy,add_le_add_iff_left] at e
  exact e

theorem shift_num {x y z w : Real M} (a : Harm x z) (b : Harm y w) :
    num x y ≼ₕ num z w := by
  obtain ⟨k,q⟩ := a
  obtain ⟨l,t⟩ := hs b
  refine ⟨k+l,fun n => ?_⟩
  calc
    _ ≤ num x z n + (num z w n + num w y n) :=
      ll (num_tri x z y n) (monoR _ (num_tri _ w _ n))
    _ ≤ k*fac n + (num z w n + l*fac n) := add_le_add (q _) (monoR _ (t _))
    _ = _ := by ring

/-- The interval for the minimum pairwise distance divided by the sum
of the three pairwise distances starts at [2/16,3/16]. Its complement
under u ↦ 1-2u is a subinterval of the printed parameter interval. -/
def den (n : N M) := iter 16 (fun _ k => k*4) n
def digit4 (x : Real M) (i : N M) := if bit x i = 0 then (0 : N M) else 2
def codeNum (x : Real M) (n : N M) := iter 2 (fun i k => k*4 + digit4 x i) n
theorem denStep (M : Model.{u}) : Step (M:=M) (fun _ k => k*4) :=
  fun _ k => dprod k (Num.const _)
theorem digitDef {x : Γ → Real M} (h : RV A x) (u : Num A i) :
    Num A (fun z => digit4 (x z) (i z)) :=
  Num.cond ((h.bit.call u).eq (Num.const _)) (Num.const _) (Num.const _)
theorem codeStep (x : Real M) : Step (fun i k => k*4 + digit4 x i) :=
  fun i k => (dprod k (Num.const _)).add (digitDef (RV.const x) i)
theorem denDef (a : Num A i) : Num A (fun z => den (i z)) :=
  Num.iter (s:=fun _ _ k => k*4) (Num.const _) a (dprod (Num.norm (V.last _)) (Num.const _))
theorem codeDef {x : Γ → Real M} (h : RV A x) (a : Num A i) :
    Num A (fun z => codeNum (x z) (i z)) :=
  Num.iter (s:=fun z i k => k*4 + digit4 (x z) i) (Num.const _) a
    ((dprod (Num.norm (V.last _)) (Num.const _)).add (digitDef h.up.up (Num.norm (V.last _).up)))
theorem den0 (M : Model.{u}) : den (0 : N M) = 16 := iter_zero _ (denStep M)
theorem denS (i : N M) : den (S i) = den i * 4 := iter_succ _ (denStep M) i
theorem code0 (x : Real M) : codeNum x 0 = 2 := iter_zero _ (codeStep x)
theorem codeS (x : Real M) (i : N M) :
    codeNum x (S i) = codeNum x i * 4 + digit4 x i := iter_succ _ (codeStep x) i

theorem ratioUnique {x y : Real M} (h : ∀ i, codeNum x i ≤ codeNum y i + 1)
    (k : ∀ i, codeNum y i ≤ codeNum x i + 1) : x = y := by
  have eq (i : N M) : codeNum x i = codeNum y i := by
    apply D.ind (r:=fun j => codeNum x j = codeNum y j) _ _ _ i
    · apply Num.eq <;> apply codeDef <;> fr
    · rw [code0,code0]
    intro j ih
    have a := h (S j)
    have b := k (S j)
    rw [codeS,codeS,ih,add_assoc,add_le_add_iff_left] at a b
    rw [codeS,codeS,ih]
    have t : ¬ (2:N M) ≤ 0+1 := by rw [zero_add,twoDef,addOne]; exact fun h => ir _ (Sle.mp h)
    unfold digit4 at *
    by_cases hx : bit x j = 0 <;> by_cases hy : bit y j = 0 <;>
      simp only [hx,hy,ite_true,ite_false] at a b ⊢ <;> first | exact (t a).elim | exact (t b).elim
  apply Real.by_bit
  intro i
  have a := eq (S i)
  rw [codeS,codeS,eq i,add_right_inj] at a
  have t : (2:N M) ≠ 0 := by rw [twoDef,addOne]; exact sn _
  unfold digit4 bit at a
  unfold bit
  split <;> split <;> simp_all [Ne.symm t]
end IU823FO.CM642
