import IU881TightPaths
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

theorem means_order (d : NativeFair M μ) (h : Process M Z₁)
    (e : M.mem E (ActualBorel M)) (b : M.mem B (ActualBorel M)) (v : M.sub E B) (i : N M) :
    means M μ E Z₁ i ≤ means M μ B Z₁ i := by
  have r := integral_add (h.unit i) d
  exact (cv_le (r.unit e) (r.unit b)).mpr (finite_mono r.law b e v)

theorem means_split (d : NativeFair M μ) (h : Process M Z₁)
    (e : M.mem E (ActualBorel M)) (b : M.mem B (ActualBorel M)) (v : M.sub B E) (n : N M) :
    fold n (means M μ E Z₁) =
      fold n (means M μ (ClopenDiff M E B) Z₁) + fold n (means M μ B Z₁) := by
  rw [← fold_add (h.meansC _ _) (h.meansC _ _)]
  apply fold_congr (h.meansC _ _) ((h.meansC _ _).add (h.meansC _ _))
  intro i _
  have r := integral_add (h.unit i) d
  unfold means integ
  rw [finite_split r.law e b v,cv_add (r.unit (borel_diff_two e b)) (r.unit b)]

def featureLoss (δ : SR M) (Z₁ Z₂ : N M → Real M → M.obj) (n : N M) :=
  changeSeq (component δ Z₁ n) (component δ Z₂ n)

theorem feature_path (t : narrow δ) (h : Process M Z₁) (g : Process M Z₂) (n : N M) (x : Real M) :
    fold (pow n) (sequenceAt (featureLoss δ Z₁ Z₂ n) x) =
      metric (pow n) (feature δ (sequenceAt Z₁ x) n) (feature δ (sequenceAt Z₂ x) n) := by
  rw [featureLoss,metric_fold (component_process h t n) (component_process g t n),
    component_value h t,component_value g t]

theorem bounded_loss (d : NativeFair M μ) (t : narrow δ) (h : Process M Z₁) (g : Process M Z₂)
    (e : M.mem E (ActualBorel M)) (w : 1 ≤ amount M μ E + ε)
    (v : ∀ x : Real M, M.mem x.v E → boundedPath (changeSeq Z₁ Z₂) k x) (n : N M) :
    fold (pow n) (means M μ (IU882.C M) (featureLoss δ Z₁ Z₂ n)) ≤ 2*ε + 2*δ*δ*ordVal k := by
  have p : Process M (featureLoss δ Z₁ Z₂ n) := (component_process h t n).changed (component_process g t n)
  have u := (actualBorel_sigma M).2.1
  have r := ((actualBorel_spec _).mp e).1
  have l := borel_diff_two u e
  have y := amount_split d u e r
  rw [amount_top d] at y
  have j : 0 ≤ 2*δ*δ := by
    have := mul_self_nonneg δ; grind only
  have c := mul_nonneg j (ord_nonneg k)
  have bound (x : Real M) := fold_nonnegative (n:=pow n) (p.seq x).1 (fun i _ => ((p.seq x).2 i).1)
  have f := (fold_between (n:=pow n) d p l (le_refl 0) (show (0 : SR M) ≤ 2 by grind only)
    (fun x _ => ⟨bound x,(feature_path t h g n x).le.trans (feature_forward t (h.seq x) (g.seq x) n).1⟩)).2
  have b := (fold_between (n:=pow n) d p e (le_refl 0) c (fun x a => by
    have s := v x a n
    rw [metric_fold h g] at s
    exact ⟨bound x,(feature_path t h g n x).le.trans
      ((feature_forward t (h.seq x) (g.seq x) n).2.trans (mul_le_mul_of_nonneg_left s j))⟩)).2
  have i := mul_le_mul_of_nonneg_left (amount_unit d e).2 c
  rw [means_split d p u e r]
  grind only

theorem delta_choice (g : 0 ≤ δ) (h : 0 < ε) :
    ∃ t : SR M, 0 < t ∧ narrow t ∧ 2*t*t*δ ≤ ε := by
  obtain ⟨n,y⟩ := density_small g h
  have b := density_narrow n
  have e := (mul_le_mul_of_nonneg_left (finer n) g).trans y.le
  have u := mul_le_mul_of_nonneg_right (show 2*density (S n) ≤ 1 by unfold narrow at b; grind only)
    (mul_nonneg g b.1)
  exact ⟨_,density_pos (S n),b,by grind only⟩

def traceRow (β m : Nat) (u : N M) (k : N M) := prices d β m k u

theorem trace_ok (ad : AD M) (β m : Nat) (u : N M) : Process M (traceRow d β m u) :=
  ⟨fun i y => tag_price_code d _ _ (Num.const _) i y,fun k => tag_price_unit d ad _ _ _ k⟩

def observedVector (β m : Nat) (δ : SR M) (n i u : N M) :=
  component δ (traceRow d β m u) n i

def movedVector (δ : SR M) (n : N M) (e : Arrow M β m) (i : N M) :=
  arrowPrice (observedVector d β m δ n i) e

theorem moved_ok (ad : AD M) (t : narrow δ) (n : N M) (e : Arrow M β m) :
    Process M (movedVector d δ n e) :=
  (component_process (trace_ok d ad β m e.1) t n).changed
    ((component_process (trace_ok d ad β m e.2.2) t n).composed d.m e.2.1)

theorem one_edge_bound (ad : AD M) (p : conullAt d (edgesFinite d β m)) (i : Arrow M β m)
    (y : i ∈ arrows M β m) (k : N M) :
    ∃ c : SR M, 0 ≤ c ∧ ∀ t : SR M, narrow t → ∀ n : N M,
      fold (pow n) (means M d.μ (IU882.C M) (movedVector d t n i)) ≤ 2*density k + 2*t*t*c := by
  obtain ⟨U,f,l⟩ := p
  have h := trace_ok d ad β m i.1
  have g := (trace_ok d ad β m i.2.2).composed d.m i.2.1
  obtain ⟨j,E,b,w,v⟩ := Process.tight d.m (h.changed g) f (fun x u => l x u i y) k
  exact ⟨_,ord_nonneg j,fun _ t n => bounded_loss d.m t h g b w v n⟩
end IU881.Freeze.Block.Fourier
