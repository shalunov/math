import CohenInternal.WeakDef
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

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Listing.Path (timeD)
theorem weak_null (ad : AD M) (B : Real M) :
    ∃ E : M.obj, M.sub E (M.power M.omega) ∧
      (∀ r : Real M, M.mem r.v E ↔ ¬WeakThree B r) ∧ FairNull M E := by
  obtain ⟨E,t,h⟩ := weak_section B
  refine ⟨E,t,h,fun j => ?_⟩
  obtain ⟨U,d,k⟩ := weak_conull ad B (S j)
  obtain ⟨W,v⟩ := mark_set (fun _ w => Mark U (S j) w)
    (markD (RV.const U) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨W,fun n => ?_,fun r b => ?_⟩
  · have e : Hit W 0 n = Hit U (S j) n := by funext i;simp only [Hit,v]
    rw [charge,e]
    exact (bound_iff _ _).mp d n
  obtain ⟨s,a,c⟩ := k r ((h _).mp b)
  exact ⟨s,(v _ _).mpr a,c⟩

theorem weak_cone (ad : AD M) (dc : DC M) (B : Real M) :
    ∃ c : Real M, ∀ x, TLe c x → ∀ y, MartinLof x y → WeakThree B y := by
  obtain ⟨_,_,h,v⟩ := weak_null ad B
  obtain ⟨c,t⟩ := fixed_null dc v
  exact ⟨c,fun x u y m => not_not.mp fun z => t x u y m ((h y).mpr z)⟩

/-- Inputs match generic_residual and recover in the predecessor packet.
The target for recover is G alone, without a stronger mixed conclusion. -/
theorem full_pair (ad : AD M) (a : bit W 0 ≠ 1) (b : bit W 1 = 1)
    (d : Dense B) (f : ∀ G, AllOpen B G → OneGeneric A G)
    (h : ∀ G, OneGeneric A G → ∀ k, Thin (fun r => ¬Recover A (join A G) G r) k) :
    Full W (S 1) (ReadsWord A W (S 1)) := by
  let E := fun T => AllOpen B (atTime M T 0) ∧
    WeakThree (join A (atTime M T 0)) (atTime M T 1)
  have t := timeD (V.root M) (Num.const 0)
  have s : D (base M) E := (allOpenD (RV.const _) t).and
    (weakD ((RV.const A).join t) (timeD (V.root M) (Num.const _)))
  apply Full.mono (E:=E)
  · apply Full.extend _ s
    apply Full.mono (E:=fun T => AllOpen B (atTime M T 0))
    · apply (full_one W (allOpenD (RV.const B) t)).mpr
      simp only [push_spec,ite_true]
      exact ⟨fun e => (a e).elim,fun _ => ⟨B,d,fun _ v => v⟩⟩
    intro T u
    refine ⟨fun _ k => ?_,fun e => (e b).elim⟩
    apply (weak_conull ad (join A (atTime M T 0)) k).sub
    intro r v w
    apply v
    simpa only [E,push_spec,ite_eq_right (Ne.symm nz),ite_true] using And.intro u w
  intro T v
  have g := f _ v.1
  exact read_pair a b g v.2.random (generic_weak (h _ g) v.2)

end CohenWords.Internal
