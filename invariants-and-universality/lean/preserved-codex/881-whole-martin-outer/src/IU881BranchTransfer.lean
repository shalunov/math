import IU881TreeDiscount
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

def safeOn (z : Real M) (k : N M) (E : M.obj) :=
  ∀ x : Real M, M.mem x.v E → ∀ n, k ≤ n → 1 ≤ room d z k x n

def capital (z : Real M) (a : N M) := amount M (atLaw d z) (inputCell M a)

def childBound (z : Real M) (k : N M) (E U : M.obj) (x : Real M) (n : N M) :=
  let a := digit x n
  let r := weight M (atLaw d z) (TapeMeet M E U) a
  r*r*density (digitDepth n) ≤ room d z k x n * (capital d z a * capital d z a) * weight M d.μ U a

def guarded (z : Real M) (k : N M) (E U : M.obj) (n : N M) :=
  ∀ x : Real M, M.mem x.v E → childBound d z k E U x n

theorem guardedD (z : Real M) (k : N M) (E U : M.obj) (v : Num A i) :
    D A (fun t => guarded d z k E U (i t)) := by
  apply D.allR
  have x := RV.view (V.last A)
  have c := digitV x v.up
  have p := weightV (atLaw d z) (TapeMeet M E U) c
  have g := cutValV ((V.const (atLaw d z)).rd (inputCellV c))
  have q : SV A.up (fun t => density (digitDepth (i t.1))) :=
    (meshCode (startV 0 2 v.up)).ord (V.const _)
  exact (x.v.mem (V.const _)).imp (((p.mul p).mul q).le
    (((roomV d z k x v.up).mul (g.mul g)).mul (weightV d.μ U c)))

theorem get_child (x : Real M) (v : belowWord 2 (digit x n) c)
    (h : M.mem E (ActualBorel M)) (t : M.mem U (ActualBorel M)) :
    (∃ y : Real M, M.mem y.v E ∧ digit y (S n) = c ∧ digit x n = digit y n) ∨
    marked M c (TapeMeet M E U) = M.empty := by
  by_cases s : ∃ u, M.mem u (marked M c (TapeMeet M E U))
  · obtain ⟨u,b⟩ := s
    obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp
      (marked_borel c (borel_meet h t))).1 _ b)
    rw [marked,tapeMeet_spec,tapeMeet_spec] at b
    have r := leaf_sub (k:=digitDepth n) (a:=digit x n) ⟨x,rfl⟩ v _ b.1
    rw [inputCell_spec,view_eq] at r
    have j := at_next (l:=0) (k:=n) (a:=digit x n) ⟨x,rfl⟩ v
    rw [inputCell_spec,view_eq] at b
    exact .inl ⟨y,b.2.1,((canonical_word j y).mp b.1.2).symm,cyl_eq (agreeCyl r.2)⟩
  exact .inr (eqSub (fun i w => (s ⟨i,w⟩).elim) (subNil _))

theorem control_child (ad : AD M) (h : M.mem E (ActualBorel M)) (t : M.mem U (ActualBorel M))
    (s : safeOn d z k E) (v : k ≤ n) (g : guarded d z k E U (S n))
    (x : Real M) (p : M.mem x.v E) (c : N M) (b : belowWord 2 (digit x n) c) :
    let r := weight M (atLaw d z) (TapeMeet M E U) c
    let q := probs d 2 (digit x n) z c
    let f := capital d z (digit x n)
    r*r*density (digitDepth (S n)) ≤
      (room d z k x (S n) * (f*f) * (q*q)) * weight M d.μ U c := by
  have r := s x p (S n) (ll v (le_of_lt (next n)))
  have a : Level (digitDepth n) (digit x n) := ⟨x,rfl⟩
  dsimp only
  rcases get_child x b h t with ⟨y,u,j,m⟩|e
  · have w := g y u
    unfold childBound at w
    dsimp only at w
    have l : capital d z c = capital d z (digit x n) * probs d 2 (digit x n) z c :=
      (price_product d ad a b z).symm
    rw [j,← room_local d z m v,l] at w
    exact w.trans_eq (by grind only)
  have w : weight M (atLaw d z) (TapeMeet M E U) c = 0 := by
    rw [weight,amount,e,(at_probability d ad z).2.1,cv_zero]
  rw [w,mul_zero]
  have j := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans r)
    (mul_self_nonneg (capital d z (digit x n)))) (mul_self_nonneg (probs d 2 (digit x n) z c)))
    (weight_nonneg d.μ U c)
  grind only
end IU881.Freeze.Block.Fourier
