import IU881DigitPrices
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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

variable (T₁ : Motion l m) {r s t u v : N M}

def transports (v u : N M) :=
  ∀ x k, T₁.image (neighbor l m v k x) = neighbor l m u k (T₁.go x)

theorem transport_of_difference (g : ∀ (x : Real M) (k c : N M),
    belowWord m (Cyl x (start l m k)) c →
    difference l m k (Cyl x (start l m (S k))) c v →
    difference l m k (T₁.image (Cyl x (start l m (S k)))) (T₁.image c) u)
    (p : star (width M m) v) : transports T₁ v u := by
  intro x k
  have q := neighbor_child l m v k x
  have e := T₁.mapsChild (k:=k) ⟨x,rfl⟩ q
  have w := g x k _ q (neighbor_difference l k x p.1)
  rw [T₁.image_cyl] at e w
  exact neighbor_unique _ e w

theorem transport_shear (l : N M) (p : r < width M m) (q : s < width M m)
    (e : r ≠ s) (h : t = 0 ∨ t = 1) (y : star (width M m) v) :
    transports (signedShear (offsets l p q e) h) v (tagMap (width M m) r s v) :=
  transport_of_difference _ (fun x k _ a z =>
    shear_difference p q e h x (actual_child l m k x) a y z) y

theorem transport_translation (l : N M) (p : r < width M m) (e : 0 < width M m)
    (h : t = 0 ∨ t = 1) (y : star (width M m) v) :
    transports (translation l (plus l r) e h) v v :=
  transport_of_difference _ (fun x k _ a z =>
    translation_difference p e h x (actual_child l m k x) a z) y

theorem transport_prefix (p : n < l) (e : 0 < width M m) (y : star (width M m) v) :
    transports (prefixFlip l n e) v v := by
  apply transport_of_difference _ _ y
  intro x k c a z i g
  rw [prefix_image p e x (actual_child l m k x) g,prefix_image p e x a g,z i g]

theorem tag_readback (g : transports T₁ v u) (x : Real M) (k : N M) :
    taggedPrice d l m u k (T₁.go x) =
      transformed d T₁ (Cyl x (start l m k)) (neighbor l m v k x) x := by
  rw [transformed,g x k,T₁.image_cyl]
  rfl

theorem tree_component {J : N M → M.obj} (g : typedOn m a J) (v : belowWord m a c) :
    M.sub (J c) (treeSum m a J) := by
  induction m generalizing a with
  | zero => rw [treeSum,show c = a from v]; exact subId _
  | succ m ih =>
    rw [treeSum]
    rcases v with p|p
    · exact subChain (ih g.left p) (cut_add_increasing (tree_mem g.left) (tree_mem g.right))
    rw [cutAdd_comm (tree_mem g.left) (tree_mem g.right)]
    exact subChain (ih g.right p) (cut_add_increasing (tree_mem g.right) (tree_mem g.left))

def tagLoss (v u : N M) (x : Real M) (k : N M) :=
  squareChange M (taggedPrice d l m v k x) (taggedPrice d l m u k (T₁.go x))

theorem tag_component (g : transports T₁ v u) (x : Real M) (k : N M) :
    M.sub (tagLoss d T₁ v u x k) (loss d T₁ x k) := by
  rw [tagLoss,tag_readback d T₁ g]
  exact tree_component (J:=fun c => squareChange M (raw d m (Cyl x (start l m k)) c (observes d x))
    (transformed d T₁ (Cyl x (start l m k)) c x)) (fun _ _ => square_mem (separation_cut _ _))
    (neighbor_child l m v k x)

/-- This is the tagged displacement series preceding straightening.
Its full set is independent of both tags. -/
theorem tag_series (ad : AD M) (e : eligible d T₁) (g : transports T₁ v u)
    (x : Real M) (t : M.mem x.v (commonSet d T₁)) : CutSummable M (tagLoss d T₁ v u x) := by
  have w (k) : M.mem (tagLoss d T₁ v u x k) (NumberCuts M) := square_mem (separation_cut _ _)
  have j := Num.norm (V.root M)
  have b : wordTable M (NumberCuts M) (tagLoss d T₁ v u x) :=
    word_table (square_change_V (tag_price_code d l m (Num.const v) j (RV.const x))
      (tag_price_code d l m (Num.const u) j (RV.const (T₁.go x)))) w
  have z := tag_component d T₁ g x
  apply eventual_sum_comparison b _ (fun k => subChain (z k) (loss_bound d T₁ ad x k))
    (motion_series d T₁ ad e x t) 0 (qOne M)
  intro k _
  exact subChain (show M.sub (CutMul M (CutOne M) (tagLoss d T₁ v u x k)) (tagLoss d T₁ v u x k)
    from by rw [unitMul (w k)]; exact subId _) (z k)

end IU881.Freeze.Block
