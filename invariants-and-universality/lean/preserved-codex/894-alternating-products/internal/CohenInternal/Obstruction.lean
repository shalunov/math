import CohenInternal.LocalSuffix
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

theorem escapesD (A : Real M) (r d : Op M) (j : N M) {x : Γ → Real M} (v : RV C x) :
    D C (fun t => Escapes A r d j (x t)) := by
  apply D.allN; apply D.allN
  let u := (Num.norm (V.last C)).up
  let z := Num.norm (V.last C.up)
  have c := (commitsPC A d (kon j) ident.left ident.right).localPred (u.cp z)
  simp only [lo_cp,hi_cp] at c
  exact c.imp (hitsD r (Listing.graphD v.up.up) (((Num.const _).cp z.lo).cp u)).neg

theorem cat_escape_region (A : Real M) (n e : N M) (r d : Op M) (j : N M) :
    CatRegion M (CatEscape A n e r d j) := by
  intro Γ C F X t g
  let b := banksD A n t (Num.const n)
  exact (catFailureD (Num.const e) (RV.const A) b g).and (escapesD A r d j (b.join g))

theorem mix_escape_region (A : Real M) (n e : N M) (r d : Op M) (j : N M) :
    MixRegion M (MixEscape A n e r d j) := by
  intro Γ C F X Z t g y
  let b := banksD A n t (Num.const n)
  exact (mixFailureD (Num.const e) (RV.const A) b g y).and
    (escapesD A r d j ((b.join g).join y))

/-- At a failure, the two forward indices are fixed before choosing
the budgeted family. One level and one high rectangle avoid all its tables. -/
theorem cat_obstruction (ad : AD M) (den : Density M) (f : ¬CatFull A W n) :
    ∃ U, EndsCL W n U ∧ ∃ e, ∀ p : Op M, WithinBudget A p →
      ∃ r d, CatForward A n e p r ∧ SearchSpec A U (S n) r d ∧ ∃ j w,
        High W n w (fun T => Typical (look w n) (CatEscape A n e r d j T)) ∧
        ¬∃ t, Accepted U (S n) r (cp (cp j t) w) A := by
  obtain ⟨U,l,e,h⟩ := cat_search ad f
  refine ⟨U,l,e,fun p b => ?_⟩
  obtain ⟨r,d,y,u,j,v⟩ := h p b
  obtain ⟨w,k⟩ := cat_localize ad den (Y:=CatEscape A n e r d j)
    (cat_escape_region _ _ _ _ _ _) v
  exact ⟨r,d,y,u,j,w,k,cat_no_table l u k.rect⟩

theorem mix_obstruction (ad : AD M) (den : Density M) (f : ¬MixFull A W n) :
    ∃ U, EndsCL W n U ∧ ∃ e, ∀ p : Op M, WithinBudget A p →
      ∃ r d, MixForward A n e p r ∧ SearchSpec A U (S (S n)) r d ∧ ∃ j w,
        High W n w (fun T => Typical (look w n)
          (fun g => Relative99 (MixEscape A n e r d j T g) (look w (S n)))) ∧
        ¬∃ t, Accepted U (S (S n)) r (cp (cp j t) w) A := by
  obtain ⟨U,l,e,h⟩ := mix_search ad f
  refine ⟨U,l,e,fun p b => ?_⟩
  obtain ⟨r,d,y,u,j,v⟩ := h p b
  obtain ⟨w,k⟩ := mix_localize ad den (Y:=MixEscape A n e r d j)
    (mix_escape_region _ _ _ _ _ _) v
  exact ⟨r,d,y,u,j,w,k,mix_no_table l u
    (k.mono (E':=fun T => Typical (look w n) (fun g => Many (look w (S n)) (MixEscape A n e r d j T g))) (fun _ t => t.mono fun _ q => q.many)).rect⟩

end CohenWords.Internal
