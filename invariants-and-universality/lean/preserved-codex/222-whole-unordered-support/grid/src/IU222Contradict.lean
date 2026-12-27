import IU222NoSpread
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


open Directions
variable {B D : N M → Real M → Z M} {H R : Z M} {z : N M}
local notation "Σₜ" => IU863.Labels.Walsh.total


variable {B₀₀ : Real M → Real M → Z M} {l : N M}


theorem cap_enough (e : Enough d n a) (v : 0 < H) :
    32 * weightCount d * cap n H < volume a * H := by
  unfold Enough at e
  have g := mul_lt_mul_of_pos_right e v
  unfold cap
  grind

theorem squeeze {B : Real M → Real M → Z M} (t : ZRR B) (V : 0 < H)
    (bound : ∀ r s, delta m B r s ≤ cap n H) (e : Enough d n a)
    (c : Broad m H B)
    (q : ∀ i, i = 0 ∨ i = 1 → Soft m a (cap n H) B (eight M) (bank d i))
    (j : Soft m a (cap n H) B (baseDelay d) toggleBit)
    (L : N M) (D₀ : SignalD M F) (F₀ : ∀ r s, Agree r s L → F r = F s)
    (p : Approx B F (S (S a))) : False := by
  have U : ZRR (fun r => B (F r)) :=
    fun _ _ _ _ r s => t (D₀ r) s
  have A : Grid (plus L (baseDelay d)) (fun r => B (F r)) :=
    fun _ _ h => congrArg B (F₀ _ _ (fun i x => h i (tll x (leP _ _))))
  have Y : Approx B F (S 1) := relax (P:=fun r => B r ≠ B (F r)) (k:=S (S a)) p (monoS (monoS (zle _)))
  refine pressure_impossible (m:=m) (k:=a) (d:=d) (B₀₀:=fun r => B (F r)) (l:=plus L (baseDelay d)) (R:=cap n H) (H:=H) U A (leQ L (baseDelay d)) V (cap_pos n V)
    (fun r s => bound (F r) (F s))
    (fun i j => pass_quiet (F:=F) (B₀₀:=B) (m:=m) (k:=a) (R:=cap n H) (Y₀:=bank d i) (n:=eight M) p (q i j) (fun j => gate_symmetry (tag 0) (plus d j) i))
    (pass_quiet (F:=F) (B₀₀:=B) (m:=m) (k:=a) (R:=cap n H) (Y₀:=toggleBit) (n:=baseDelay d) p j (toggle_symmetry (tag 0))) (pass_broad Y c) (cap_enough e V)

theorem inconsistent (ad : AD M) (y : Chart k f) (G : M.obj) (E : Real M)
    (t : Indices M T) (v : 0 < n) (b d : N M) (u : Real M) (m : N M) (w : 0 < h) (l : 0 < z)
    (e : Enough d n a) :
    let B := composite k f G E n T b d u m h z
    let H := levelNorm m (weighted h z) z m
    Broad m H B →
    (∀ i, i = 0 ∨ i = 1 → Soft m a (cap n H) B (eight M) (bank d i)) →
    Soft m a (cap n H) B (baseDelay d) toggleBit → False := by
  intro B H c q j
  obtain ⟨L,F,D₀,F₀,p⟩ := image_approx ad y G E n t b d u m h z (S (S a))
  exact squeeze (B:=B) (H:=H) (F:=F) (m:=m) (n:=n) (d:=d) (a:=a)
    (compositeD y G E n t b d u m h z) (norm_pos m w l)
    (image_bound y G E t v b d u m w l) e c q j L D₀ F₀ p

theorem rare_late {J : N M → Real M → Prop} (ad : AD M) (d : ChoiceDef M J)
    (u : ∀ i j, i ≤ j → ∀ r, J i r → J j r)
    (w : AE M (fun r => ∃ i, J i r)) (k : N M) :
    ∃ i, Thin (fun r => ¬ J i r) k := by
  let P := fun r => ∃ i, J i r
  have p : Region M P := by
    intro Γ A r h
    exact D.exN (d (Num.norm (V.last _)) h.up)
  let T := fun i r => P r ∧ ¬J i r
  have t : ChoiceDef M T := fun i r => (p r).and (d i r).neg
  obtain ⟨i,x⟩ := shrink_to_empty ad t
    (fun _ _ h _ z => ⟨z.1,fun a => z.2 (u _ _ h _ a)⟩)
    (fun _ h => (h 0).1.elim fun j l => (h j).2 l) (S k)
  refine ⟨i,((raw_law ad p).mp w (S k) |>.either x).sub ?_⟩
  intro r z
  exact if l : P r then .inr ⟨l,z⟩ else .inl l

end Switch
end IU222FO.Decode
