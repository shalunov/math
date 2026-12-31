import CohenInternal.Banks
import RR.ModelFlipCube
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open FirstJump.Prescribed.Internal (OneGeneric repeatPC selfPC native_open)
open Listing.Lottery.Shift.Energy (flip flip_bit other)

theorem generic_strict (g : OneGeneric A G) : ¬TLe G A := by
  intro v
  have p := repeatPC (selfPC v ident.left).neg
  obtain ⟨W,h⟩ := represents p.1
  rcases g _ _ p h 0 with t|⟨n,k⟩
  · obtain ⟨w,s,a,b⟩ := (native_open h _ _).mp t
    rw [lo_cp] at b
    exact b a
  let Y := flip n G
  have u : Agree G Y n := by
    intro i l
    unfold Y
    rw [flip_bit,ite_eq_right (ne_of_lt l)]
  apply k Y u
  apply (native_open h _ _).mpr
  refine ⟨Cyl Y (S n),0,own _ _,?_⟩
  simp only [lo_cp]
  intro z
  have e := (agreeCyl z) n (next _)
  change bit (flip n G) n = bit G n at e
  rw [flip_bit,ite_eq_left rfl,other] at e
  split at e <;> rename_i h
  · exact nz (e.trans h)
  exact h e.symm

theorem ml_strict (m : MartinLof B R) : ¬TLe R B := by
  intro d
  let f := fun i : N M => cp 1 (Cyl R (S (S (lo i))))
  have v : Computes (bit B) f := (kon 1).pair
    (Computes.tab (r:=fun _ => bit R) ident.left.succ.succ (Computes.ap d ident.right))
  obtain ⟨W,h⟩ := represents v.1
  have e (i z) : Mark W i z ↔ z = Cyl R (S (S i)) := by
    rw [h]
    simp only [f,lo_cp]
    exact ⟨fun ⟨_,t⟩ => (cp_inj t).2.symm,by rintro rfl;exact ⟨0,rfl⟩⟩
  have t : Sparse W := by
    constructor
    · intro j w p
      rw [(e _ _).mp p,Cyl,lo_tab]
      exact next _
    exact fun _ _ _ a b _ => ((e _ _).mp a).trans ((e _ _).mp b).symm
  obtain ⟨i,z⟩ := m _ _ v h t.budget
  exact z ⟨_,(e _ _).mpr rfl,own _ _⟩

theorem fresh (l : TLe A B) (h : ¬TLe G B) : degree (join B G) ≠ degree A :=
  fun e => h ((join_r B G).trans (((degree_eq _ _).mp e).1.trans l))

theorem fair_exists (l : TLe A B) (u : MartinLof B R) :
    Fair (M:=M) (degree A) (degree (join B R)) :=
  ⟨degree B,below_names.mpr l,B,R,rfl,u,rfl⟩

theorem old_bound (d : Category A B G) (h : Old (M:=M) (degree A) (degree (join B G)) y₀) :
    LeD (M:=M) y₀ (degree B) := by
  obtain ⟨l,_,a,V,S,rfl,u,rfl⟩ := h
  have g := below_names.mp l
  have b := join_le (below_names.mp a) (TLe.refl V)
  exact below_names.mpr (d V S ((join_l _ _).trans g) ((join_r _ _).trans g)
    fun f W w => u f W (Computes.trans b w))

end CohenWords.Internal
