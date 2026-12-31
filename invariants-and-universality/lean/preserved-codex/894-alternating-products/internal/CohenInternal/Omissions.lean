import CohenInternal.Changes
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

def Omits (g : Grid n w) (a : Fn M) (m s : N M) :=
  ∀ i, i < m → g.get s (a i) ≠ 0

theorem omitsD (g : Grid n w) (f : Inside a) (m : N M) : LocalPred M (Omits g a m) := by
  intro Γ C I s
  apply D.allN
  let i := Num.norm (V.last C)
  exact (i.lt (Num.const _)).imp
    ((g.getD s.up ((FnV.fixed f).call i)).eq (Num.const _)).neg

theorem omissions_bound (g : Grid n w) (f : Inside a) (m : N M)
    (p : 0 < w) (v : ∀ i, i < m → a i < n)
    (inj : ∀ i j, i < m → j < m → a i = a j → i = j) :
    times m (tally (Omits g a m) (volume w n)) ≤ times w (volume w n) := by
  have d : LocalPred M (Omits g a m) := omitsD g f m
  have t := copies_card (Z:=fun s => Omits g a m s ∧ s < volume w n)
    (fun s => (d s).and (s.lt (Num.const _))) (tally_card d _) m
  let F := fun z => cp (g.get (hi z) (a (lo z))) (g.set (hi z) (a (lo z)) 0)
  have e : Inside F := by
    let i := Num.norm (V.root M)
    let j := (FnV.fixed f).call i.lo
    exact graph_exists ((g.getD i.hi j).cp (g.setD i.hi j (Num.const _)))
  apply t.le (copies_card (Z:=fun s => s < volume w n)
    (fun s => s.lt (Num.const _)) (segment_card _) w) e
  · rintro _ ⟨i,s,l,⟨_,h⟩,rfl⟩
    unfold F
    rw [lo_cp,hi_cp]
    exact ⟨_,_,g.good h (v _ l),(g.switch h _ p).1,rfl⟩
  rintro _ _ ⟨i,s,l,⟨q,h⟩,rfl⟩ ⟨i',s',l',⟨q',h'⟩,rfl⟩ y
  simp only [F,lo_cp,hi_cp] at y
  obtain ⟨b,c⟩ := cp_inj y
  have z : i = i' := by
    apply inj _ _ l l'
    apply byContradiction;intro a
    have t := g.selected h (v _ l) p
    rw [c,g.other h' (v _ l) a p] at t
    exact q' _ l t
  subst i'
  have u := g.undo h (v i l) p
  rw [c,b,g.undo h' (v i l) p] at u
  rw [u]

theorem omit_rare {g : Grid n (pow h)} (f : Inside a)
    (v : ∀ i, i < pow (plus b₀ h) → a i < n)
    (inj : ∀ i j, i < pow (plus b₀ h) → j < pow (plus b₀ h) → a i = a j → i = j) :
    Rare (volume (pow h) n) b₀ (Omits g a (pow (plus b₀ h))) := by
  have t := omissions_bound g f _ (pow_pos _) v inj
  rw [power_left,power_left,stretch_assoc] at t
  exact cancel_stretch t

end CohenWords.Internal
