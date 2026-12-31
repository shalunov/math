import CohenInternal.Codes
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

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

theorem set_in (g : Grid n w) (i : N M) :
    Inside (fun z => g.set (hi z) i (lo z)) :=
  graph_exists (g.setD (Num.norm (V.root M)).hi (Num.const _) (Num.norm (V.root M)).lo)

theorem reassign (g : Grid n w) (r : i < n) (d : LocalPred M D₀) (e : LocalPred M D₁)
    (f : ∀ s, s < volume w n → D₀ s → g.get s i = 0)
    (b : ∀ s, s < volume w n → D₀ s → ∀ t, t < w → D₁ (g.set s i t)) :
    times w (tally D₀ (volume w n)) ≤ tally D₁ (volume w n) := by
  let m := volume w n
  have t := copies_card (Z:=fun s => D₀ s ∧ s < m)
    (fun s => (d s).and (s.lt (Num.const _))) (tally_card d m) w
  apply t.le (tally_card e m) (set_in g i)
  · rintro _ ⟨v,s,a,⟨u,h⟩,rfl⟩
    rw [lo_cp,hi_cp]
    exact ⟨b _ h u _ a,(g.switch h _ a).1⟩
  rintro _ _ ⟨v,s,a,⟨u,h⟩,rfl⟩ ⟨v',s',a',⟨u',h'⟩,rfl⟩ y
  rw [lo_cp,hi_cp,lo_cp,hi_cp] at y
  have z := g.undo h r a
  have z' := g.undo h' r a'
  rw [f _ h u,y] at z
  rw [f _ h' u'] at z'
  have q := g.selected h r a
  rw [y,g.selected h' r a'] at q
  rw [q,z.symm.trans z']

theorem one_selected (g : Grid n w) (r : i < n) :
    times w (tally (fun s => g.get s i = 0) (volume w n)) ≤ volume w n := by
  have d : LocalPred M (fun s => g.get s i = 0) :=
    fun s => (g.getD s (Num.const _)).eq (Num.const _)
  have e : LocalPred M (fun s => s < volume w n) := fun s => s.lt (Num.const _)
  have v := reassign (D₀:=fun s => g.get s i = 0) (D₁:=fun s => s < volume w n) g r d e (fun _ _ y => y) (fun _ l _ _ t => (g.switch l _ t).1)
  exact ll v ((tally_card (P:=fun s => s < volume w n) e _).subset (segment_card _) (fun _ h => h.2))

theorem two_selected {g : Grid n (pow h)} (x : i < n) (y : j < n) (v : i ≠ j)
    (d : LocalPred M D₀)
    (f : ∀ s, s < volume (pow h) n → D₀ s → g.get s i = 0 ∧ g.get s j = 0) :
    Rare (volume (pow h) n) (plus h h) D₀ := by
  have e : LocalPred M (fun s => g.get s j = 0) :=
    fun s => (g.getD s (Num.const _)).eq (Num.const _)
  have b := reassign (D₁:=fun s => g.get s j = 0) g x d e (fun _ a b => (f _ a b).1)
    (fun _ a b _ c => (g.other a y (Ne.symm v) c).trans (f _ a b).2)
  have a := one_selected g y
  rw [power_left] at b a
  rw [Rare,stretch_assoc]
  exact ll (stretch_mono _ b) a

end CohenWords.Internal
