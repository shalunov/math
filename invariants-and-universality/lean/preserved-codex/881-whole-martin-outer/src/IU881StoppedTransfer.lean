import IU881StoppedSeries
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

theorem transferred_series (p : Process M Z₁) (q : Process M Z₂) (w : transfers M d.μ Z₁ Z₂)
    (h : conullAt d (fun x => CutSummable M (fun n => Z₁ n x))) :
    conullAt d (fun x => CutSummable M (fun n => Z₂ n x)) := by
  have t := summability_test q
  obtain ⟨U,b,j⟩ := h
  refine ⟨_,(amount_full d.m t.borel).mpr ?_,fun _ a => (tapeSet_real t.code _).mp a⟩
  apply le_antisymm (amount_unit d.m t.borel).2
  apply scale_vanish (δ:=1) zero_le_one
  intro n
  obtain ⟨a,E,y,r,s⟩ := p.tight d.m b j n
  obtain ⟨F,f,g⟩ := stopped_finite d p q w a
  have e := amount_order d.m (borel_meet y f.1) t.borel (by
    intro z v
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (borel_meet y f.1)).1 _ v)
    obtain ⟨u,i⟩ := (tapeMeet_spec _ _ _).mp v
    apply (tapeSet_real t.code _).mpr
    have l : (fun k => stopped Z₁ Z₂ a k x) = fun k => Z₂ k x :=
      funext fun k => ite_eq_left (s x u k)
    exact l ▸ g x i)
  have a : amount M d.μ E = amount M d.μ (TapeMeet M E F) :=
    congrArg (cutVal M) (conull_meet d.m y f.1 f.2)
  grind only

theorem rail_support (d : NativeFair M μ) (p : UnitRail M P) (q : UnitRail M Q)
    (e : M.mem E (ActualBorel M)) (b : M.mem B (ActualBorel M)) (s : M.sub B E)
    (h : ∀ x : Real M, M.mem x.v E → P x = if M.mem x.v B then Q x else M.empty) :
    railIntegral P μ E = railIntegral Q μ B := by
  have t := fair_law d
  have a := rail_local_eq p q t b (fun x v => (h x (s _ v)).trans (ite_eq_left v))
  have z := fixed_integral p d (borel_diff_two e b) (Y:=M.empty) ⟨numerical_zero M,subNil _⟩
    (fun x v => by
      obtain ⟨r,l⟩ := (clopenDiff_spec _ _ _).mp v
      exact (h x r).trans (ite_eq_right l))
  rw [cv_zero] at z
  have g := integ_split d p e b
  have l : TapeMeet M E B = B := M.ext _ _ fun x =>
    (tapeMeet_spec _ _ _).trans ⟨And.right,fun v => ⟨s x v,v⟩⟩
  rw [l] at g
  have v : integ M μ P E = integ M μ P B := by grind only
  exact ((integ_value d p e).symm.trans
    ((congrArg (fun j : SR M => j.pos.v) v).trans (integ_value d p b))).trans a

def tested (l : N M) (m : Nat) (P Q : N M → Real M → M.obj) :=
  ∀ n a, Level (start l m n) a → ∀ E, M.mem E (ActualBorel M) →
    railIntegral (P n) d.μ (historyEvent d a E) = railIntegral (Q n) d.μ (historyEvent d a E)

def nextAdapted (l : N M) (m : Nat) (P : N M → Real M → M.obj) :=
  ∀ x : Real M, ∃ W, Process M W ∧ ∀ (i : N M) (z : Real M),
    Cyl z (start l m (S i)) = Cyl x (start l m (S i)) → P i z = W i (observes d z)

theorem stop_slice (p : Process M Z₁) (t : nextAdapted d l m Z₁) (g : 0 < width M m)
    (w : Level (start l m n) a) (k : N M) :
    ∃ E, M.mem E (ActualBorel M) ∧ ∀ z : Real M, M.mem z.v (inputCell M a) →
      (keep Z₁ k n z ↔ M.mem z.v (historyEvent d a E)) := by
  obtain ⟨x,rfl⟩ := w
  obtain ⟨W,r,y⟩ := t x
  have e := r.cut_test n (ord_nonneg k)
  refine ⟨_,e.borel,fun z u => ?_⟩
  rw [inputCell_spec,view_eq] at u
  rw [history_mem,and_iff_right u.2,tapeSet_real e.code,keep]
  have b := (canonical_word (n:=start l m n) ⟨x,rfl⟩ z).mp u.2
  have f : fold n (sequenceAt Z₁ z) = fold n (sequenceAt W (observes d z)) := by
    apply fold_congr (p.seq z).1 (r.seq _).1
    intro i j
    have a : start l m (S i) ≤ start l m n := by
      rcases Sle.mpr j with w|w
      · rw [w]; exact refl _
      exact .inr (line_strict _ g w)
    exact congrArg (cutVal M) (y i z (lower_cell a b.symm))
  rw [f]

theorem stop_transfer (p : Process M Z₁) (q : Process M Z₂)
    (t : nextAdapted d l m Z₁) (g : 0 < width M m) (r : tested d l m Z₁ Z₂) :
    transfers M d.μ Z₁ Z₂ := by
  intro k n
  have u := (actualBorel_sigma M).2.1
  have f := fair_law d.m
  have b := rail_finite ((stop_process p p k).unit n) f
  have c := rail_finite ((stop_process p q k).unit n) f
  apply congrArg (cutVal M)
  apply assemble_level b c u (start l m n)
  intro a w
  obtain ⟨E,e,h⟩ := stop_slice d p t g w k
  have y : M.mem (inputCell M a) (ActualBorel M) := native_borel_cylinder _ _
  have j := history_borel d a e
  have z : M.sub (historyEvent d a E) (inputCell M a) := fun _ v => ((tapeMeet_spec _ _ _).mp v).1
  have eq {Z : N M → Real M → M.obj} (v : Process M Z) :
      railIntegral (stopped Z₁ Z k n) d.μ (inputCell M a) =
        railIntegral (Z n) d.μ (historyEvent d a E) :=
    rail_support d.m ((stop_process p v k).unit n) (v.unit n) y j z
      (fun x u => by rw [stopped,h x u])
  rw [marked,meet_top y,eq p,eq q,r n _ w E e]
end IU881.Freeze.Block.Fourier
