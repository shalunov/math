import K852Fibre
import J821Paste
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

/-- Realize any definable binary relation by a genuine set of pairs. -/
theorem internalize {P : Real M → Real M → Prop}
    (d : ∀ {Δ : Type u} {B : Ctx M Δ} {x y : Δ → Real M}, RV B x → RV B y →
      D B (fun t => P (x t) (y t))) :
    ∃ R : M.obj, Typed M R ∧ ∀ a b, Rel R a b ↔ P a b := by
  let X := IU851.C M
  let T := fun z => ∃ a b : Real M, z = M.ordered a.v b.v ∧ P a b
  have dt : D (base M) T := by
    apply D.exR; apply D.exR
    let a := (RV.view (V.last (base M))).up
    let b := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (a.v.ord b.v)).and (d a b)
  obtain ⟨R,h⟩ := sep (M.power (M.power X)) dt
  refine ⟨R,fun z hz => ?_,fun a b => ⟨?_,?_⟩⟩
  · obtain ⟨x,y,r,_⟩ := ((h z).mp hz).2
    exact ⟨x,y,r⟩
  · intro r
    obtain ⟨x,y,e,t⟩ := ((h _).mp r).2
    obtain ⟨p,q⟩ := op_inj (M:=M) e
    rwa [Real.ext p,Real.ext q]
  · exact fun t => (h _).mpr ⟨pair_bound ((M.power_spec _ _).mpr a.sub)
      ((M.power_spec _ _).mpr b.sub),a,b,rfl,t⟩

theorem thin_lower {P : Real M → Prop} {k l : N M} (p : Thin P k)
    (e : l ≤ k) : Thin P l := by
  obtain ⟨U,u,w⟩ := p
  let n := (Num.norm (V.root M)).hi
  obtain ⟨E,h⟩ := mark_set (fun _ => Mark U k) (markD (RV.const _) (Num.const _) n)
  refine ⟨E,(bound_iff _ _).mpr ?_,fun a t => ?_⟩
  · intro m
    have q : Hit E l m = Hit U k m := by funext v; simp only [Hit,h]
    have v := (bound_iff _ _).mp u m
    obtain ⟨r,rfl⟩ := apart e
    rw [charge,q]
    apply ll _ v
    rw [stretch_assoc]
    have a (b s : N M) : b ≤ stretch b s := by
      apply D.ind (r:=fun j => b ≤ stretch b j) _ _ _ s
      · exact (Num.const _).le (stretchD (Num.const _) (Num.norm (V.root _)))
      · rw [stretch_zero]; exact refl _
      intro j z; rw [stretch_s]; exact ll z (leP _ _)
    exact a _ _
  obtain ⟨v,p,c⟩ := w a t
  exact ⟨v,(h _ _).mpr p,c⟩

def Numeric (M : Model.{u}) (f : Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → Num A (fun t => f (x t))

def BoundedOff (f : Real M → N M) (U : Real M) :=
  ∃ m, ∀ a, ¬OpenAt U 0 a → f a ≤ m

variable {f : Real M → N M} {U W : Real M} {k : N M}
theorem offD (d : Numeric M f) : Region M (BoundedOff f) := by
  intro Γ A x t
  apply D.exN
  apply allR
  let a := RV.view (V.last A.up)
  exact (openD t.up.up (Num.const _) a).neg.imp
    ((d a).le (Num.norm (V.last A)).up)

/-- Near-minimal open supersets of some upper tail lose little
against every other such superset, independently of its threshold. -/
theorem small_loss (u : Optimal (BoundedOff f) k U) (v : BoundedOff f W) :
    Thin (fun a => OpenAt U 0 a ∧ ¬OpenAt W 0 a) k := by
  obtain ⟨H,t,e⟩ := shrink U 0 0 (openR W 0) (openO _ _)
  obtain ⟨i,p⟩ := u.1
  obtain ⟨j,q⟩ := v
  have b : BoundedOff f H := by
    refine ⟨plus i j,fun a h => ?_⟩
    by_cases m : OpenAt U 0 a
    · exact ll (q a (fun z => h ((e a).mpr ⟨m,z⟩))) (leQ _ _)
    exact ll (p a m) (leP _ _)
  exact (approximate_thin u b t).sub fun a l => ⟨l.1,fun z => l.2 ((e a).mp z).2⟩

theorem one_hot (d : Numeric M f) :
    ∃ R : M.obj, Total M R ∧ ∀ a b, Rel R a b → ∀ i, bit b i = 1 ↔ f a = i := by
  let P := fun a (b : Real M) => ∀ i, bit b i = 1 ↔ f a = i
  obtain ⟨R,_,r⟩ := internalize (P:=P) (by
    intro Γ A x y t v
    apply D.allN
    let n := Num.norm (V.last A)
    exact ((bitD v.up n).eq (Num.const _)).iff ((d t.up).eq n))
  refine ⟨R,fun a => ?_,fun a b => (r a b).mp⟩
  obtain ⟨B,h⟩ := sep M.omega ((V.const (f a).v).eq (V.root M))
  let b : Real M := ⟨B,fun t w => ((h t).mp w).1⟩
  refine ⟨b,(r _ _).mpr (fun i => ?_)⟩
  rw [bit_one]
  change M.mem i.v B ↔ _
  rw [h,and_iff_right i.ok]
  exact ⟨N.ext,congrArg N.v⟩
end IU852FO
