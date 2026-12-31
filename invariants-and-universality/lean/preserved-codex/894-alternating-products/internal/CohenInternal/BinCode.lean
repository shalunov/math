import CohenInternal.CategoryEnd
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

def slots (k : N M) := S (lastWord k)

theorem slotsD (k : Num C I) : Num C (fun z => slots (I z)) :=
  ((FnV.fixed (lastWordPC (o:=Null M) ident).1).call k).s

theorem slot_bound (v : Level k i) : i < slots k := ltS.mpr (level_le _ _ v)

def BinsOf (k x t : N M) :=
  lo t = k ∧ ∀ z, Mask (hi t) z ↔ Level k z ∧ look x z = 0

theorem binsOfD (k : Num C I) (x : Num C J) (t : Num C K₀) :
    D C (fun z => BinsOf (I z) (J z) (K₀ z)) := by
  apply D.and (t.lo.eq k);apply D.allN
  let v := Num.norm (V.last C)
  exact (maskD t.hi.up v).iff ((levelD k.up v).and ((x.up.look v).eq (Num.const _)))

theorem bins_ready (k x : N M) : BinsOf k x (minim (BinsOf k x)) := by
  apply (min_spec (P:=BinsOf k x) (fun t => binsOfD (Num.const _) (Num.const _) t) _).1
  obtain ⟨m,g⟩ := Finite.mask_of_pred (P:=fun w => Level k w ∧ look x w = 0)
    (fun w => (levelD (Num.const _) w).and (((Num.const _).look w).eq (Num.const _)))
    ⟨slots k,fun _ t => slot_bound t.1⟩
  exact ⟨cp k m,lo_cp _ _,by rw [hi_cp];exact g⟩

def mixSeries (h : N M) : Series M where
  tickets k := volume (pow h) (slots k)
  table z := minim (BinsOf (lo z) ((canon (slots (lo z)) (pow h)).enumer (hi z)))
  ticketsIn := graph_exists (volumeD (Num.const _) (slotsD (Num.norm (V.root M))))
  tableIn := by
    let i := Num.norm (V.root M)
    apply graph_exists
    apply minD (P:=fun z => BinsOf (lo (asN M z))
      ((canon (slots (lo (asN M z))) (pow h)).enumer (hi (asN M z))))
    exact binsOfD i.lo.up (canonD (slotsD i.lo.up) (Num.const _) i.hi.up) (Num.norm (V.last _))
  nonempty _ := volume_positive _ (pow_pos _)

theorem mixSeries_spec (h k s : N M) :
    BinsOf k ((canon (slots k) (pow h)).enumer s) ((mixSeries h).table (cp k s)) := by
  have z (u : N M) : BinsOf (lo u) ((canon (slots (lo u)) (pow h)).enumer (hi u))
      ((mixSeries h).table u) := bins_ready _ _
  have t := z (cp k s)
  rw [lo_cp,hi_cp] at t
  exact t

end CohenWords.Internal
