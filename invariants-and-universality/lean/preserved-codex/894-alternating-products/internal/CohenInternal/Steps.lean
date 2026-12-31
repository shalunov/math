import CohenInternal.Strict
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

theorem no_fair (d : Category A B G) (l : ¬TLe G B) :
    ¬Fair (M:=M) (degree A) (degree (join B G)) :=
  fun v => l ((join_r B G).trans (below_names.mp
    (old_bound d ⟨below_names.mpr (TLe.refl _),v⟩)))

theorem category_step (d : Category A B G) (l : ¬TLe G B)
    (e : B = A ∨ Fair (M:=M) (degree A) (degree B)) :
    Edge (M:=M) (degree A) (degree (join B G)) (degree B) := by
  refine .inr ⟨no_fair d l,?_⟩
  rcases e with rfl | p
  · refine .inr ⟨rfl,?_⟩
    rintro ⟨y,h⟩
    have b := old_bound d h
    obtain ⟨_,_,a,V,S,rfl,m,rfl⟩ := h
    exact ml_strict m ((join_r _ _).trans ((below_names.mp b).trans (below_names.mp a)))
  exact .inl ⟨⟨below_names.mpr (join_l _ _),p⟩,fun _ => old_bound d⟩

theorem fair_step (l : TLe A B) (m : MartinLof B R)
    (h : B = A ∨ Recover A B B R) :
    Edge (M:=M) (degree A) (degree (join B R)) (degree B) := by
  refine .inl ⟨⟨below_names.mpr l,B,R,rfl,m,rfl⟩,?_⟩
  rintro _ ⟨b,V,S,rfl,t,d⟩
  rcases h with rfl|q
  · exact b
  have f := join_le (below_names.mp b) (TLe.refl V)
  obtain ⟨v,w⟩ := (degree_eq _ _).mp d
  have e := (join_l B R).trans (w.trans
    (join_le ((join_r A V).trans (join_l _ S)) (join_r _ _)))
  exact below_names.mpr ((q V S ((join_l _ _).trans v) ((join_r _ _).trans v)
    (fun g U u => t g U (Computes.trans f u)) e).trans f)

theorem recover_join (h : Mixed A B G R) (l : ¬TLe G B) :
    Recover A (join B G) (join B G) R :=
  h _ (TLe.refl _) fun p => l ((join_r _ _).trans p)

/-- A pointwise terminal split for the exact fixed-G predecessor conclusion. -/
theorem prescribed_split (g : FirstJump.Prescribed.Internal.OneGeneric A G)
    (r : ∀ k, Thin (fun t => ¬Recover A (join A G) G t) k) (w : WeakThree (join A G) R) :
    Edge (M:=M) (degree A) (degree (join A G)) (degree A) ∧
    Edge (M:=M) (degree A) (degree (join (join A G) R)) (degree (join A G)) := by
  refine ⟨category_step (category_empty g) (generic_strict g) (.inl rfl),
    fair_step (join_l _ _) w.random (.inr ?_)⟩
  intro V S a b m v
  exact join_le (join_l _ _) (generic_weak r w V S a b m ((join_r _ _).trans v))

end CohenWords.Internal
