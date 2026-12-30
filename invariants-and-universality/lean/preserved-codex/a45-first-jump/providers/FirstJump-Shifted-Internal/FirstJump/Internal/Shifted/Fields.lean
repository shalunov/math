import FirstJump.Internal.Shifted.Decode
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


variable {L : Real M → Real M → Prop} {F : Real M → M.obj}
variable {f β C τ μ : Real M → Real M} {d : N M}

/-- Decode only the presentation and the unique minimum. Representatives
of output degrees remain bound by the existential inside Condition P. -/
def Decoding (L : Real M → Real M → Prop) (y b B t m : Real M) :=
  y = present b B t ∧ L b B ∧ Minimum (K b (Names B)) m

theorem decode_field (dL : BiRegion M L) (a : ∀ b B, L b B → Coordinates B)
    (v : Field (fun x => (f x).v))
    (q : ∀ x, Decoding L (f x) (β x) (C x) (τ x) (μ x))
    (g : Real M → Real M → Real M → Real M → Real M)
    (gD : ∀ {Γ : Type u} {A : Ctx M Γ} {b B t m : Γ → Real M},
      RV A b → RV A B → RV A t → RV A m → RV A (fun z => g (b z) (B z) (t z) (m z))) :
    Field (fun x => (g (β x) (C x) (τ x) (μ x)).v) := by
  apply field_of_def
  intro Γ A x h
  apply V.spec (r:=fun z w => ∃ b B t m, Decoding L (f (x z)) b B t m ∧ w = (g b B t m).v)
  · apply D.exR
    apply D.exR
    apply D.exR
    apply D.exR
    let b := (RV.view (V.last A.up)).up.up.up
    let B := (RV.view (V.last A.up.up)).up.up
    let t := (RV.view (V.last A.up.up.up)).up
    let m := RV.view (V.last A.up.up.up.up)
    have y : RV A (fun z => f (x z)) := v.graph h
    exact ((Representation.eqD y.up.up.up.up.up (presentVarD b B t)).and
      ((dL b B).and (minimumKD b B m))).and
        ((V.last A).up.up.up.up.eq (gD b B t m).v)
  intro z w
  obtain ⟨e,l,r⟩ := q (x z)
  constructor
  · rintro ⟨b,B,t,m,⟨u,j,k⟩,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := decode_unique (a _ _ l) (a _ _ j) (e.symm.trans u)
    rw [k.unique r]
  intro e₀
  exact ⟨_,_,_,_,q (x z),e₀⟩

structure Parameters (F : Real M → M.obj) (L : Real M → Real M → Prop) (d : N M)
    (f β C τ μ : Real M → Real M) : Prop where
  selected : Selected (InCollection F (Eligible L) d) f
  bases : Field (fun x => (β x).v)
  charts : Field (fun x => (C x).v)
  shifts : Field (fun x => (τ x).v)
  minima : Field (fun x => (μ x).v)
  coords : ∀ x, Coordinates (C x)
  decode : ∀ x, Decoding L (f x) (β x) (C x) (τ x) (μ x)
  random : ∀ x, MartinLof x (μ x)
  condition : ∀ x, ∃ r, F (f x) = degree r ∧ ConditionP (β x) (C x) (μ x) (τ x) r d

theorem parameters (dL : BiRegion M L) (a : ∀ b B, L b B → Coordinates B)
    (v : Selected (InCollection F (Eligible L) d) f) :
    ∃ β C τ μ, Parameters F L d f β C τ μ := by
  have h (x : Real M) : ∃ b B t m, Decoding L (f x) b B t m ∧ MartinLof x m ∧
      ∃ r, F (f x) = degree r ∧ ConditionP b B m t r d := by
    obtain ⟨b,B,t,m,r,w,p,j,k,g,l⟩ := selected_random v x
    exact ⟨b,B,t,m,⟨w,p,k⟩,g,r,j,l⟩
  let β := fun x => choose (h x)
  let C := fun x => choose (choose_spec (h x))
  let τ := fun x => choose (choose_spec (choose_spec (h x)))
  let μ := fun x => choose (choose_spec (choose_spec (choose_spec (h x))))
  have k := fun x => choose_spec (choose_spec (choose_spec (choose_spec (h x))))
  have e : ∀ x, Decoding L (f x) (β x) (C x) (τ x) (μ x) := fun x => (k x).1
  have q := decode_field dL a v.field e
  exact ⟨β,C,τ,μ,v,q (fun b _ _ _ => b) (fun b _ _ _ => b),
    q (fun _ B _ _ => B) (fun _ B _ _ => B),q (fun _ _ t _ => t) (fun _ _ t _ => t),
    q (fun _ _ _ m => m) (fun _ _ _ m => m),fun x => a _ _ (e x).2.1,e,
    fun x => (k x).2.1,fun x => (k x).2.2⟩

end FirstJump.Internal.Shifted
