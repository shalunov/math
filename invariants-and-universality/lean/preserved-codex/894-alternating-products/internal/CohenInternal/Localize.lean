import CohenInternal.HighDef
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

def Localizes (W : Real M) (n : N M) :=
  ∀ X : M.obj, ¬ Full W n (fun T => ¬ M.mem T X) → ∃ u, High W n u (fun T => M.mem T X)

theorem localizesD (W : Real M) (n : Num C I) :
    D C (fun z => Localizes W (I z)) := by
  apply D.all
  let x := V.last C
  apply D.imp (fullNotMemD W n.up x).neg
  apply D.exN
  exact highMemD W n.up.up (Num.norm (V.last C.up)) x.up

theorem Localizes.apply (v : Localizes W n) (d : D (base M) E)
    (h : ¬Full W n (fun T => ¬ E T)) : ∃ u, High W n u E := by
  obtain ⟨X,t⟩ := sep (Nodes M) d
  have b : ¬Full W n (fun T => ¬ M.mem T X) :=
    fun a => h (a.restrict.mono fun T z e => z.2 ((t T).mpr ⟨z.1,e⟩))
  obtain ⟨u,g⟩ := v X b
  exact ⟨u,g.mono fun T x => ((t T).mp x).2⟩

theorem local_zero (W : Real M) : Localizes W 0 := by
  intro X h
  have y := not_not.mp (mt (full_zero W (fun T => ¬M.mem T X)).mpr h)
  obtain ⟨U,t⟩ := seq_exists M (f:=fun _ => M.pair M.empty M.empty) (V.const _)
  refine ⟨0,U,?_,fun i l => (lt0 _ l).elim,fun T b => ?_⟩
  · rw [cut,t];exact (M.pair_spec _ _ _).mpr (.inl rfl)
  rw [cut,t,M.pair_spec] at b
  rcases b with rfl|rfl <;> exact y

theorem local_step_at (ad : AD M) (den : bit W n = 1 → Density M) (v : Localizes W n) : Localizes W (S n) := by
  intro X h
  let S₀ := fun T r => M.mem (push T n r) X
  let F := fun w T => HighDraw W n w (S₀ T)
  have d : Family M F := by
    intro Γ C I V₀ i t
    apply highDrawD W (Num.const _) i
    · exact (pushD t.up.up (Num.const _) (RV.view (V.last _))).mem (V.const _)
    exact (pushD t.up.up.up (Num.const _) (RV.view (V.last _))).mem (V.const _)
  have g : ¬Full W n (fun T => ∀ w, ¬ F w T) := by
    intro u
    apply h
    apply Full.extend _ ((V.root M).mem (V.const X)).neg
    apply u.mono
    intro T c
    have k : Region M (S₀ T) :=
      fun r => (pushD (V.const _) (Num.const _) r).mem (V.const _)
    apply byContradiction
    intro b
    obtain ⟨w,l⟩ := local_draw_at ad den k b
    exact c w l
  obtain ⟨w,z⟩ := not_full_some ad (Y:=fun w T => ¬ F w T) (fun i t => (d i t).neg) g
  obtain ⟨e,a⟩ := v.apply (d (Num.const _) (V.root M)) z
  exact High.extend X a

theorem local_step (ad : AD M) (den : Density M) (v : Localizes W n) : Localizes W (S n) :=
  local_step_at ad (fun _ => den) v

/-- Localizing a large event backwards at all depths of the model. -/
theorem localize (ad : AD M) (den : Density M) (d : D (base M) E)
    (h : ¬Full W n (fun T => ¬E T)) : ∃ u, High W n u E := by
  have y : Localizes W n := D.ind (r:=Localizes W) (localizesD W (Num.norm (V.root M)))
    (local_zero W) (fun _ => local_step ad den) n
  exact y.apply d h

end CohenWords.Internal
