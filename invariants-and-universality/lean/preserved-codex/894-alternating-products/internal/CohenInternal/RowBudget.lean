import CohenInternal.CategoryTable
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

def rowEvent (t v : N M) (X : Real M) := Mask (look (hi t) v) (Cyl X (lo t))

theorem rowR (t v : N M) : Region M (rowEvent t v) :=
  fun x => maskD (Num.const _) (cylD x (Num.const _))

theorem rowL (t v : N M) : Local (lo t) (rowEvent t v) := by
  intro X Y g a
  unfold rowEvent
  rw [← cyl_eq g]
  exact a

theorem row_eq (t v : N M) : size (rowEvent t v) (lo t) = count (Row t v) := by
  have e : slice (rowEvent t v) (lo t) = Row t v := by
    apply funext;intro w;apply propext
    constructor
    · rintro ⟨X,rfl,h⟩
      exact ⟨⟨X,rfl⟩,h⟩
    rintro ⟨⟨X,rfl⟩,h⟩
    exact ⟨X,rfl,h⟩
  rw [size,e]

/-- Invalid and over-budget rows emit nothing. Exact-cardinality lottery
rows remain unchanged. The estimate includes all finite test horizons. -/
theorem TableRow.paid (h : TableRow p) (A : Real M) : WithinBudget A p := by
  intro V j t u m
  let v := Cyl V (lo t)
  let W := atTest p A V
  let e := cp (cp j t) u
  by_cases b : ∃ w, Hit W e m w
  · obtain ⟨_,_,_,w,l,c,_⟩ := b
    obtain ⟨y,⟨x,rfl⟩,_⟩ := (h _ _ _ _ _ _).mp c
    rw [Cyl,lo_tab] at l
    obtain ⟨z,rfl⟩ := apart l
    have a : size (stage W e (plus (lo t) z)) (plus (lo t) z) ≤
        size (rowEvent t v) (plus (lo t) z) := by
      apply size_mono (stageR _ _ _) (rowR _ _)
      intro r g
      exact ((h.at_pair _ _ _ _ _ _).mp (stage_open r g)).2
    rw [size_scale (rowR t v) (rowL t v),row_eq] at a
    exact ll (stretch_mono _ a) (scale_le y _)
  have y : charge W e m = 0 := (Card.zero (P:=Hit W e m) (fun w t => b ⟨w,t⟩)).value
  change stretch (charge W e m) _ ≤ _
  rw [y,zero_stretch]
  exact zle _

theorem constrained_category (ad : AD M) (den : Density M) (f : ¬CatFull A W n) :
    ∃ U, EndsCL W n U ∧ ∃ e p r d,
      TableRow p ∧ CatForward A n e p r ∧ SearchSpec A U (S n) r d ∧ ∃ j w,
        High W n w (fun T => Typical (look w n) (CatEscape A n e r d j T)) ∧
        ¬∃ t, Accepted U (S n) r (cp (cp j t) w) A := by
  obtain ⟨U,g,e,v⟩ := cat_obstruction ad den f
  obtain ⟨p,t⟩ := category_table M
  obtain ⟨r,d,b,j,k⟩ := v p (t.paid A)
  exact ⟨U,g,e,p,r,d,t,b,j,k⟩

end CohenWords.Internal
