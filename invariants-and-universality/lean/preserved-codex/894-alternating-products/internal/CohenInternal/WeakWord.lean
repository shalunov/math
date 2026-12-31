import CohenInternal.Experiment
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

def CatFull (A W : Real M) (n : N M) :=
  Full W n (fun T => ∃ D : Real M, Dense D ∧
    ∀ G, AllOpen D G → Category A (bank A T n n) G)

def MixFull (A W : Real M) (n : N M) :=
  Full W n (fun T => ∃ D : Real M, Dense D ∧
    ∀ G, AllOpen D G → ∀ k, Thin (fun r => ¬Mixed A (bank A T n n) G r) k)

/-- The effective part of Lemma 3.3, at all internal lengths and
with exactly the displayed category/measure order. -/
theorem mixed_word_weak (ad : AD M) (A W : Real M) (n : N M) :
    MixFull A W n ↔
    Full W n (fun T => ∃ D : Real M, Dense D ∧ ∀ G, AllOpen D G → ∀ r,
      WeakThree (join (bank A T n n) G) r → Mixed A (bank A T n n) G r) := by
  constructor
  · intro u
    apply Full.mono u
    rintro T ⟨D₀,b,h⟩
    exact ⟨D₀,b,fun g t => (mixed_weak_iff ad (bank_above A T n n)).mp (h g t)⟩
  intro u
  apply Full.mono u
  rintro T ⟨D₀,b,h⟩
  exact ⟨D₀,b,fun g t => (mixed_weak_iff ad (bank_above A T n n)).mpr (h g t)⟩

theorem empty_word (A W : Real M) : Full W 0 (ReadsWord A W 0) := by
  apply (full_zero _ _).mpr
  exact read_local (fun _ h => (lt0 _ (IU823FO.trans (next _) h)).elim)
    (fun _ h => (lt0 _ h).elim)

theorem only_index (h : i < 1) : i = 0 := (ltS.mp h).resolve_right (lt0 _)

theorem short_alt (W : Real M) : Alternates W 1 :=
  fun i h => (sn i (only_index h)).elim

theorem single_fair (A : Real M) (u : bit W 0 = 1) (v : MartinLof A (atTime M T 0)) :
    ReadsWord A W 1 T := by
  apply read_local (short_alt _)
  intro i l
  obtain rfl := only_index l
  rw [bank_zero]
  exact ⟨fun _ => ⟨v,fun j e => (sn j e.symm).elim⟩,fun k => (k u).elim⟩

theorem single_category (A : Real M) (b : bit W 0 ≠ 1) (g : OneGeneric A (atTime M T 0)) :
    ReadsWord A W 1 T := by
  apply read_local (short_alt _)
  intro i l
  obtain rfl := only_index l
  rw [bank_zero]
  exact ⟨fun h => (b h).elim,fun _ => ⟨g,category_empty g⟩⟩

theorem full_single_fair (A : Real M) (u : bit W 0 = 1) : Full W 1 (ReadsWord A W 1) := by
  apply Full.mono (E:=fun T => MartinLof A (atTime M T 0)) _ (fun _ => single_fair A u)
  apply (full_one W (mlD (RV.const A) (timeD (V.root M) (Num.const 0)))).mpr
  simp only [push_spec,ite_true]
  refine ⟨fun _ k => ?_,fun e => (e u).elim⟩
  obtain ⟨U,_,_,_,b,_,_,_,_,_,h,_⟩ := Oracle.universal_test A
  exact (budget_cover b k).sub fun r g => not_not.mp (mt (h r).mpr g)

theorem full_single_category (A : Real M) (u : bit W 0 ≠ 1) (b : Dense B)
    (d : ∀ G, AllOpen B G → OneGeneric A G) : Full W 1 (ReadsWord A W 1) := by
  apply Full.mono (E:=fun T => AllOpen B (atTime M T 0)) _ (fun _ h => single_category A u (d _ h))
  apply (full_one W (allOpenD (RV.const B) (timeD (V.root M) (Num.const 0)))).mpr
  simp only [push_spec,ite_true]
  exact ⟨fun e => (u e).elim,fun _ => ⟨B,b,fun _ h => h⟩⟩

end CohenWords.Internal
