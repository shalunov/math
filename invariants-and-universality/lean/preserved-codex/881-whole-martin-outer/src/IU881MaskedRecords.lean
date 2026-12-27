import IU881ChildTable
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
def maskAddress (i : N M) := lo (div2 (lo i))

theorem maskAddressComp (o : Fn M) : Computes o maskAddress :=
  ((compDiv o).ap Computes.ident.left).left

def rowMask (p : Real M) := tape (fun i => bit p (maskAddress i))

theorem mask_run (p : Real M) : Computes (bit p) (fun i => bit p (maskAddress i)) :=
  (Computes.self (bitIn p)).ap (maskAddressComp _)

theorem mask_digit (p : Real M) (i : N M) :
    bit (rowMask p) i = bit p (maskAddress i) :=
  ((mask_run p).1.bit_tape _).trans (bit_bool _ _)

theorem mask_below (p : Real M) : TLe (rowMask p) p :=
  (mask_run p).cong (fun i => (mask_digit p i).symm)

def shadow (p x : Real M) := tape (fun i => bx (bit x i) (bit (rowMask p) i))

theorem shadowFn (p : Real M) (v : RV A y) :
    FnV A (fun t i => bx (bit (y t) i) (bit (rowMask p) i)) :=
  (v.up.bit.call (Num.norm (V.last A))).bx
    ((RV.const (rowMask p)).bit.call (Num.norm (V.last A)))

theorem shadowCode (p : Real M) : tapeMaps M (shadow p) :=
  fun v => (shadowFn p v).tape

theorem shadow_bit (p x : Real M) (i : N M) :
    bit (shadow p x) i = bx (bit x i) (bit (rowMask p) i) := by
  have c := (shadowFn p (A:=base M) (RV.const x)).internal M.empty
  rw [shadow,c.bit_tape]
  rcases two_bits x i with t|t <;> rcases two_bits (rowMask p) i with u|u <;> simp [t,u,bx,nz]

theorem shadow_twice (p x : Real M) : shadow p (shadow p x) = x := by
  apply Real.by_bit
  intro i; rw [shadow_bit,shadow_bit,bxlaw,bit_bool]

theorem shadow_law (m : NativeFair M μ) (p : Real M) : regularDraw M μ (shadow p) :=
  fixed_mask_law m (shadowCode p) (rowMask p) (shadow_bit p)

theorem shadow_degree (p x : Real M) : degree (join p x) = degree (join p (shadow p x)) :=
  fixed_mask_degree (rowMask p) (shadow_bit p) (mask_below p) x

def wavefront (p x z : Real M) (q : N M) :=
  ∀ i j, bx (bit x (cp (ev i) j)) (bit z (cp (ev i) j)) = bit p (q +ₘ i)

theorem initial_front (p x : Real M) : wavefront p x (shadow p x) 0 := by
  intro i j
  rw [shadow_bit,bxc _ (bx _ _),bxc (bit x _) (bit (rowMask p) _),bxlaw,bit_bool,
    mask_digit,maskAddress,lo_cp,div_even,lo_cp,zp]

theorem tag_front (g : wavefront p x z n) :
    bx (lo (tagOf d x)) (lo (tagOf d z)) = bit p n := by
  have y := g 0 0
  rw [p0,ev0,show cp (0 : N M) 0 = 0 by simp [cp]] at y
  rw [tag_leading,tag_leading]; exact y

theorem shadow_pair (v : soundInput d x) (t : soundInput d (shadow d.p x)) :
    degree (observes d x) = degree (observes d (shadow d.p x)) ∧
    ¬ TLe d.p (join (observes d x) (observes d (shadow d.p x))) := by
  have e := sound_transition d v t (shadow_degree _ _)
  exact ⟨e,fun h => sound_excludes d v
    (h.trans (join_le (TLe.refl _) ((degree_eq _ _).mp e).2))⟩
end IU881.Freeze.Block.Fourier
