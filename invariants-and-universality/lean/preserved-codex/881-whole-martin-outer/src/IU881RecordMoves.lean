import IU881ChildSampling
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}
variable {Φ : N M → Real M → M.obj}
variable {s₁ s₂ s₃ s₄ δ ε : SR M} {Ψ : N M → Real M → M.obj}
variable {J K L₁ L₂ : N M → SR M}
variable {r₁ r₂ : SR M}
variable {Z₁ Z₂ : N M → Real M → M.obj}
variable {R₁ : N M → N M → Real M → M.obj}
variable {U₀ : Real M → Real M}
def coordinateDraw (M : Model.{u}) (U₀ : Real M → Real M) :=
  ∃ f : Fn M, Inside f ∧ Function.Injective f ∧ ∀ x i, bit (U₀ x) i = bit x (f i)

theorem coordinate_law (p : NativeFair M μ) (w : tapeMaps M U₀)
    (q : coordinateDraw M U₀) : regularDraw M μ U₀ := by
  obtain ⟨f,t,h,b⟩ := q
  apply fair_draw p w
  · intro k
    obtain ⟨l,v⟩ := IU821FO.finite_bound t k
    refine ⟨S l,fun x z e i u => ?_⟩
    rw [b,b,e (f i) (ltS.mpr (v i u))]
  intro i
  refine ⟨f i,fun x => Real.by_bit (fun j => ?_)⟩
  rw [b,orbitFlip_bit,orbitFlip_bit,b,b,h.eq_iff]

theorem fixed_mask_law (p : NativeFair M μ) (w : tapeMaps M U₀)
    (z : Real M) (v : ∀ x i, bit (U₀ x) i = bx (bit x i) (bit z i)) :
    regularDraw M μ U₀ := by
  apply fair_draw p w
  · exact fun k => ⟨k,fun x y e i u => by rw [v,v,e i u]⟩
  intro i
  refine ⟨i,fun x => Real.by_bit (fun j => ?_)⟩
  rw [v,orbitFlip_bit,orbitFlip_bit,v,v]
  by_cases g : j = i
  · subst j
    rcases two_bits x i with u|u <;> rcases two_bits z i with f|f <;> simp [u,f,bx,nz]
  rw [ite_eq_right g,ite_eq_right g]

def coordinatePair (M : Model.{u}) (U₀ : Real M → Real M) :=
  ∃ f g : Fn M, Computes id f ∧ Computes id g ∧
    (∀ i, f (g i) = i) ∧ (∀ i, g (f i) = i) ∧ ∀ x i, bit (U₀ x) i = bit x (f i)

theorem coordinate_inj (h : coordinatePair M U₀) : coordinateDraw M U₀ := by
  obtain ⟨f,g,t,_,_,r,b⟩ := h
  exact ⟨f,t.1,Function.LeftInverse.injective (show Function.LeftInverse g f from r),b⟩

theorem coordinate_degree (h : coordinatePair M U₀) (x : Real M) :
    degree (join p x) = degree (join p (U₀ x)) := by
  obtain ⟨f,g,s,t,y,_,b⟩ := h
  have a : TLe (U₀ x) x := ((Computes.self (bitIn x)).ap
    (Computes.ident.trans s)).cong (fun i => (b x i).symm)
  have c : TLe x (U₀ x) := ((Computes.self (bitIn (U₀ x))).ap
    (Computes.ident.trans t)).cong (fun i => by rw [b,y])
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (c.trans (join_r _ _)),
    join_le (join_l _ _) (a.trans (join_r _ _))⟩

theorem fixed_mask_degree (z : Real M) (v : ∀ x i, bit (U₀ x) i = bx (bit x i) (bit z i))
    (e : TLe z p) (x : Real M) :
    degree (join p x) = degree (join p (U₀ x)) := by
  apply (degree_eq _ _).mpr
  constructor
  · apply join_le (join_l _ _)
    apply Computes.cong (Computes.bx (join_r _ _) (e.trans (join_l _ _)))
    intro i
    rw [v,bxlaw,bit_bool]
  apply join_le (join_l _ _)
  exact (Computes.bx (join_r _ _) (e.trans (join_l _ _))).cong fun i => (v x i).symm

def childList (M : Model.{u}) (V₀ : N M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M},
    Num A i → RV A x → RV A (fun t => V₀ (i t) (x t))
end IU881.Freeze.Block.Fourier
