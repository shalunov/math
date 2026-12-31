import Directed.Comparison
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


open FirstJump.Internal.Estimates
variable {F : Obs M} {f₀ g₀ : Γ → M.obj} {μ : Real M → Real M → Real M}

/-- Coded events record all the model events tested by Same and CoversAt. -/
def event (M : Model) (E : M.obj) (x : Real M) := M.mem x.v E

theorem coded_event {E : Real M → Prop} (e : Region M E) : ∃ B, event M B = E := by
  obtain ⟨B,h⟩ := sep (M.power M.omega) (e (RV.view (V.root M)))
  refine ⟨B,funext fun r => propext ?_⟩
  unfold event
  rw [h,view_eq]
  exact ⟨And.right,fun v => ⟨(M.power_spec _ _).mpr r.sub,v⟩⟩

theorem eventD (M : Model) (B : M.obj) : Region M (event M B) :=
  fun x => x.v.mem (V.const B)

def Coded (F : Obs M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {b : Γ → M.obj},
    RV A x → IU823FO.V A b → D A (fun a => F (x a) (event M (b a)))

def Sampler (μ : Real M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M},
    RV A x → RV A y → RV A (fun a => μ (x a) (y a))

theorem Coded.same (h : Coded F) : BiRegion M (fun x y => Same (F x) (F y)) := by
  intro Γ A x y a b
  have r : D A (fun z => ∀ E, F (x z) (event M E) ↔ F (y z) (event M E)) :=
    D.all ((h a.up (V.last _)).iff (h b.up (V.last _)))
  apply r.congr
  exact fun _ => ⟨fun w _ e => by obtain ⟨E,rfl⟩ := coded_event e; exact w E,
    fun w E => w _ (eventD _ E)⟩

theorem Sampler.ceiling (s : Sampler μ) (a : RV A x) (b : IU823FO.V A f₀)
    (u : Num A p) (v : Num A q) :
    D A (fun z => Ceiling (fun t => ¬event M (f₀ z) (μ (x z) t)) ⟨p z,q z⟩) := by
  apply D.allN
  apply D.exR
  let k := (Num.norm (V.last A)).up
  let E := RV.view (V.last A.up)
  apply D.and
  · apply allR
    let t := RV.view (V.last A.up.up)
    exact ((s a.up.up.up t).v.mem b.up.up.up).neg.imp (openD E.up (Num.const _) t)
  exact capD E (v.up.up.add k) ((stretchD u.up.up k).add (stretchD (Num.const _) v.up.up))

theorem covers_coded {C : FullClass M} {σ : Real M → Real M} :
    CoversAt σ j C ↔ ∃ k q, stretch q j < pow k ∧
      ∀ E, C (event M E) → Ceiling (fun t => ¬event M E (σ t)) ⟨q,k⟩ := by
  constructor
  · rintro ⟨k,q,w,v⟩
    exact ⟨k,q,w,fun E => v _ (eventD _ E)⟩
  rintro ⟨k,q,w,v⟩
  refine ⟨k,q,w,?_⟩
  intro E e
  obtain ⟨B,rfl⟩ := coded_event e
  exact v B

theorem Coded.covers (h : Coded F) (b : Sampler μ) (a : RV A x)
    (j : Num A p) (l : Num A q) (w : IU823FO.V A f₀) :
    D A (fun z => CoversAt (μ (x z)) (p z) (unionClass F (f₀ z) (q z))) := by
  simp only [covers_coded]
  apply D.exN
  apply D.exN
  let k := (Num.norm (V.last A)).up
  let r := Num.norm (V.last A.up)
  apply ((stretchD r j.up.up).lt (stretchD (Num.const _) k)).and
  apply D.all
  let E := V.last A.up.up
  apply D.imp _ (b.ceiling a.up.up.up E r.up k.up)
  apply D.allN
  let i := Num.norm (V.last A.up.up.up)
  exact (i.lt l.up.up.up.up).imp (h (entryD w.up.up.up.up i) E.up)

end Directed
