import CohenInternal.BinCode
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

variable {v : N M}

def Rival (p : Op M) (B Z : Real M) (g : Grid (slots k) w) (d s : N M) (R : Real M) :=
  g.get s (Cyl Z k) = 0 ∧ ∃ v, Level k v ∧ v ≠ Cyl Z k ∧
    Writes p B R d v ∧ g.get s v = 0

theorem rivalD (p : Op M) (B Z : Real M) (g : Grid (slots k) w) (d : N M) :
    ChoiceDef M (Rival p B Z g d) := by
  intro Γ C I X i x
  apply D.and ((g.getD i (Num.const _)).eq (Num.const _))
  apply D.exN
  let v := Num.norm (V.last C)
  exact (levelD (Num.const _) v).and ((v.eq (Num.const _)).neg.and
    ((writesD p (RV.const _) x.up (Num.const _) v).and ((g.getD i.up v).eq (Num.const _))))

theorem rivalL (p : Op M) (B Z : Real M) (g : Grid (slots k) w) (d s : N M) :
    Local d (Rival p B Z g d s) := by
  rintro x y a ⟨b,v,l,e,r,u⟩
  exact ⟨b,v,l,e,r.transfer (refl _) (fun _ _ => rfl) a,u⟩

theorem rival_high (p : Op M) (B Z : Real M) (g : Grid (slots k) (pow h)) (d : N M) (R : Real M) :
    Rare (volume (pow h) (slots k)) (plus h h) (fun s => Rival p B Z g d s R) := by
  have q : LocalPred M (fun s => Rival p B Z g d s R) := fun i => rivalD _ _ _ _ _ i (RV.const R)
  by_cases u : ∃ s, Rival p B Z g d s R
  · obtain ⟨_,_,v,l,e,r,_⟩ := u
    apply two_selected (g:=g) (slot_bound (show Level k (Cyl Z k) from ⟨_,rfl⟩))
      (slot_bound l) (Ne.symm e) q
    rintro s _ ⟨b,w,o,_,x,c⟩
    rw [x.unique r o l] at c
    exact ⟨b,c⟩
  have e := (tally_card (P:=fun s => Rival p B Z g d s R) q (volume (pow h) (slots k))).eq
    (Card.zero fun s t => u ⟨s,t.1⟩)
  unfold Rare
  rw [e,zero_stretch]
  exact zle _

def reserve (j u : N M) := S (S (plus (S j) (S u)))

theorem cheap_from_rivals {g : Grid (slots k) w}
    (t₀ : BinsOf k (g.enumer s₀) t) (y : g.get s₀ (Cyl Z k) = 0)
    (b : Thin (Follows p B Z k) (reserve j u))
    (v : Thin (Rival p B Z g m s₀) (reserve j u)) (l : n ≤ m) :
    Cheap p j t u (Cyl B n) n := by
  obtain ⟨U,b₁,c⟩ := b.either v
  have z := clopen_le (byTimeR p t B n) (byTimeL p t B n) b₁ (by
    rintro r ⟨w,_,_,a,h⟩
    obtain ⟨e,f⟩ := (t₀.2 w).mp a
    apply c
    by_cases i : w = Cyl Z k
    · subst w;exact .inl ⟨_,h⟩
    exact .inr ⟨y,w,e,i,h.monotone l,f⟩)
  rw [byTime_size,stretch_s] at z
  apply (split_lt _ _).resolve_right
  intro e
  let s := stretch (count (ByWord p t (Cyl B n) n)) (plus (S j) (S u))
  have x := strictR s (tll (pow_pos n) e)
  rw [p0] at x
  exact nlt e (tll x z)

end CohenWords.Internal
