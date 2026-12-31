import CohenInternal.AllBins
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

def fields (k : N M) := cp (lastWord k) (S (lastWord k))

theorem fieldsD (k : Num C I) : Num C (fun z => fields (I z)) := by
  have a := (FnV.fixed (lastWordPC (o:=Null M) ident).1).call k
  exact a.cp a.s

theorem field_bound (a : Level k i) (b : Level k j) : cp i j < fields k :=
  cp_lt (llt (sum_mono (level_le _ _ a) (level_le _ _ b)) (strictR _ (next _)))

def RowOf (k x v m : N M) := ∀ w, Mask m w ↔ Level k w ∧ look x (cp v w) = 0

theorem rowOfD {L : Γ → N M} (k : Num C I) (x : Num C J) (v : Num C K₀) (m : Num C L) :
    D C (fun z => RowOf (I z) (J z) (K₀ z) (L z)) := by
  apply D.allN
  let w := Num.norm (V.last C)
  exact (maskD m.up w).iff ((levelD k.up w).and ((x.up.look (v.up.cp w)).eq (Num.const _)))

theorem row_ready (k x v : N M) : RowOf k x v (minim (RowOf k x v)) := by
  apply (min_spec (P:=RowOf k x v)
    (fun m => rowOfD (Num.const _) (Num.const _) (Num.const _) m) _).1
  exact Finite.mask_of_pred (P:=fun w => Level k w ∧ look x (cp v w) = 0)
    (fun w => (levelD (Num.const _) w).and (((Num.const _).look
      ((Num.const _).cp w)).eq (Num.const _)))
    ⟨S (lastWord k),fun _ t => ltS.mpr (level_le _ _ t.1)⟩

def RowsOf (k x t : N M) :=
  lo t = k ∧ ∀ v, Level k v → RowOf k x v (look (hi t) v)

theorem rowsOfD (k : Num C I) (x : Num C J) (t : Num C K₀) :
    D C (fun z => RowsOf (I z) (J z) (K₀ z)) := by
  apply D.and (t.lo.eq k);apply D.allN
  let v := Num.norm (V.last C)
  exact (levelD k.up v).imp (rowOfD k.up x.up v (t.hi.up.look v))

theorem rows_ready (k x : N M) : RowsOf k x (minim (RowsOf k x)) := by
  apply (min_spec (P:=RowsOf k x) (fun t => rowsOfD (Num.const _) (Num.const _) t) _).1
  let f := fun v => minim (RowOf k x v)
  have d : Inside f := graph_exists (minD (P:=fun z => RowOf k x (asN M z))
    (rowOfD (Num.const _) (Num.const _) (Num.norm (V.root M)).up (Num.norm (V.last _))))
  refine ⟨cp k (tab (S (lastWord k)) f),lo_cp _ _,fun v l => ?_⟩
  rw [hi_cp,look_tab d (ltS.mpr (level_le _ _ l))]
  exact row_ready _ _ _

def catSeries (h : N M) : Series M where
  tickets k := volume (pow h) (fields k)
  table z := minim (RowsOf (lo z) ((canon (fields (lo z)) (pow h)).enumer (hi z)))
  ticketsIn := graph_exists (volumeD (Num.const _) (fieldsD (Num.norm (V.root M))))
  tableIn := by
    let i := Num.norm (V.root M)
    apply graph_exists
    apply minD (P:=fun z => RowsOf (lo (asN M z))
      ((canon (fields (lo (asN M z))) (pow h)).enumer (hi (asN M z))))
    exact rowsOfD i.lo.up (canonD (fieldsD i.lo.up) (Num.const _) i.hi.up) (Num.norm (V.last _))
  nonempty _ := volume_positive _ (pow_pos _)

theorem catSeries_spec (h k s : N M) :
    RowsOf k ((canon (fields k) (pow h)).enumer s) ((catSeries h).table (cp k s)) := by
  have z (u : N M) : RowsOf (lo u) ((canon (fields (lo u)) (pow h)).enumer (hi u))
      ((catSeries h).table u) := rows_ready _ _
  have t := z (cp k s)
  rw [lo_cp,hi_cp] at t
  exact t

end CohenWords.Internal
