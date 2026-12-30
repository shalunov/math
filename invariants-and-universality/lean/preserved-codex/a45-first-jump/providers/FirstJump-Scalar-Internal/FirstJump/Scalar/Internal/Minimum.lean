import FirstJump.Scalar.Internal.Effective
import RR.ModelBudget

/-! Native effectiveness and minimum preservation in arbitrary models. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

open Computes Oracle
variable {O : Real M} {o α β γ δ θ : Fn M}

variable {K : Real M → Prop}

theorem random_not_computable (h : MartinLof O Y) : ¬ TLe Y O := by
  intro a
  let f := fun i : N M => cp 1 (Cyl Y (S (S (lo i))))
  have d : Computes (bit O) f := (kon _).pair
    (Computes.tab (r:=fun _ => bit Y) ident.left.succ.succ (a.ap ident.right))
  obtain ⟨U,v⟩ := represents d.1
  have g (j w) : Mark U j w ↔ Cyl Y (S (S j)) = w := by
    rw [v]
    simp only [f,lo_cp]
    exact ⟨fun ⟨_,b⟩ => (cp_inj b).2,fun b => ⟨0,by rw [b]⟩⟩
  have t : RR.Internal.Sparse U := by
    constructor
    · intro j w p
      rw [← (g j w).mp p,Cyl,lo_tab];exact next _
    exact fun j w x p q _ => ((g j w).mp p).symm.trans ((g j x).mp q)
  obtain ⟨j,b⟩ := h _ _ d v t.budget
  exact b ⟨_,(g _ _).mpr rfl,own _ _⟩

theorem eventually_constant (O : Real M) (h : ∀ i, n ≤ i → bit Y i = a) : TLe Y O := by
  apply (ident.iflt (kon n) ((kon (Cyl Y n)).look ident) (kon a)).cong
  intro i
  split
  · exact look_tab (bitIn Y) (by assumption)
  exact (h i ((total _ _).resolve_right (by assumption))).symm

theorem random_nondyadic (h : MartinLof O Y) : NonDyadic Y := by
  intro n
  have q (i : N M) : bit Y i = 0 ∨ bit Y i = 1 := by unfold bit;split <;> simp
  constructor
  · apply Classical.byContradiction
    intro a
    exact random_not_computable h (eventually_constant O (n:=n)
      (fun i v => (q i).resolve_left (fun e => a ⟨i,v,e⟩)))
  apply Classical.byContradiction
  intro a
  exact random_not_computable h (eventually_constant O (n:=n)
    (fun i v => (q i).resolve_right (fun e => a ⟨i,v,e⟩)))

/-- All levels of any uniformly enumerable family, with no budget restriction. -/
theorem effective_pullback (a : TLe R O) (b : TLe T O)
    (c : Computes (bit O) α) (d : Enumerates α U) :
    ∃ β : Fn M, ∃ W, Computes (bit O) β ∧ Enumerates β W ∧
      ∀ j X, ¬ OpenAt W j X ↔ Pull R T (fun Y => ¬ OpenAt U j Y) X := by
  obtain ⟨z,k⟩ := Finite.compile c
  let e := cp 0 z
  have eq (j : N M) (Y : Real M) : LevelOpen O e j Y ↔ OpenAt U j Y := by
    constructor
    · rintro ⟨t,v,q⟩
      exact ⟨_,(cert_emits k d _ _).mpr ⟨t,v,rfl⟩,q⟩
    rintro ⟨w,m,q⟩
    obtain ⟨t,l,rfl⟩ := (cert_emits k d _ _).mp m
    exact ⟨t,l,q⟩
  have g := emitPC false a b e ident
  obtain ⟨W,u⟩ := represents g.1
  refine ⟨_,W,g,u,fun j X => ?_⟩
  rw [emit_open u]
  constructor
  · intro v
    obtain ⟨Y,s⟩ := Classical.not_forall.mp v
    have p : Graph R T X Y := Classical.byContradiction (fun l => s (fun h => (l h).elim))
    exact ⟨Y,fun h => s (fun _ => (eq j Y).mpr h),p⟩
  rintro ⟨Y,h,p⟩ v
  exact h ((eq j Y).mp (v Y p))

theorem random_minimum (a : TLe R O) (b : TLe T O) (p : MartinLof O Y) (h : Least K Y) :
    ∃ X, Graph R T X Y ∧ MartinLof O X ∧ NonDyadic X ∧ Least (Pull R T K) X ∧
      (∀ Z, Graph R T Z Y → Z = X) ∧ (∀ W, Graph R T X W → W = Y) := by
  obtain ⟨X,w,l⟩ := random_preimage a b p
  have u := random_nondyadic l
  exact ⟨X,w,l,u,least_pullback h u w,fun _ => unique_preimage u w,
    fun _ => unique_image (random_nondyadic p) w⟩

/-- Specialization for the closed levels used by the minimum construction. -/
theorem closed_minimum (a : TLe R O) (b : TLe T O)
    (c : Computes (bit O) α) (d : Enumerates α U) :
    ∃ β : Fn M, ∃ W, Computes (bit O) β ∧ Enumerates β W ∧
      (∀ j X, ¬ OpenAt W j X ↔ Pull R T (fun Y => ¬ OpenAt U j Y) X) ∧
      ∀ j Y, MartinLof O Y → Least (fun Z => ¬ OpenAt U j Z) Y →
        ∃ X, Graph R T X Y ∧ MartinLof O X ∧ Least (fun Z => ¬ OpenAt W j Z) X ∧
          (∀ Z, Graph R T Z Y → Z = X) ∧ (∀ V, Graph R T X V → V = Y) := by
  obtain ⟨β,W,g,v,e⟩ := effective_pullback a b c d
  refine ⟨β,W,g,v,e,fun j Y l h => ?_⟩
  obtain ⟨X,w,t,_,u,z,r⟩ := random_minimum a b l h
  exact ⟨X,w,t,⟨(e _ _).mpr u.1,fun Z q => u.2 Z ((e _ _).mp q)⟩,z,r⟩

end FirstJump.Scalar.Internal
