import RR.ModelEdges
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R : Real M} {a : Frame M} {T : Tower a} {i j k n p q : N M}

theorem pow_step (n : N M) : pow (S n) = ev (pow n) := stretch_s _ _

theorem child_small (b : Child k p) (l : k < ev q) : p < q := by
  apply (split_lt _ _).resolve_right
  intro t
  exact nlt (ll (double_le t) (child_bounds b).1) l

theorem edge_order (u : Good a R) (l : j < k) (w : k < pow n)
    (f : Edge T R n i j 0) (g : Edge T R n i k 1) : False := by
  apply D.ind (r:=fun n => ∀ j k, j < k → k < pow n →
    Edge T R n i j 0 → ¬Edge T R n i k 1) _ _ _ n j k l w f g
  · apply D.allN
    apply D.allN
    let x := (Num.norm (V.last (base M))).up
    let y := Num.norm (V.last (base M).up)
    let m := (Num.norm (V.root M)).up.up
    exact (x.lt y).imp ((y.lt (stretchD (Num.const _) m)).imp
      ((edgeD m (Num.const _) x (Num.const _)).imp (edgeD m (Num.const _) y (Num.const _)).neg))
  · intro j k t h
    rw [pow,stretch_zero] at h
    exact (nlt (ll ((ltS (b:=0)).mp h) (zle _)) t).elim
  intro n ih j k t h x y
  obtain ⟨p,b⟩ := parity j
  obtain ⟨q,c⟩ := parity k
  rw [pow_step] at h
  rcases total p q with (rfl|v)|v
  · have m := edge_cover u T n i p
    have r := (inserted u (switched M) (cp (T.level n) (cp i p))
      (by rw [switched_iff,switched_iff]; exact m)).1
    have e := children T R n i p
    rcases b with rfl|rfl
    · rcases c with rfl|rfl
      · exact ir _ t
      exact r (e.1.mp x) (e.2.2.2.mp y)
    exact nlt (child_bounds c).2 t
  · exact ih p q v (child_small c h) ((edge_parent u b).1 x) ((edge_parent u c).2 y)
  exact nlt (ll (child_bounds c).2 (ll (.inr (evlt v)) (child_bounds b).1)) t

def cut (T : Tower a) (R : Real M) (n i : N M) :=
  minim (fun k => k = pow n ∨ Edge T R n i k 0)

theorem cutD {Γ : Type u} {A : Ctx M Γ} {n i : Γ → N M}
    (v : Num A n) (w : Num A i) : Num A (fun z => cut T R (n z) (i z)) := by
  apply minD
  let k := Num.norm (V.last A)
  exact (k.eq (stretchD (Num.const _) v.up)).or (edgeD v.up w.up k (Num.const _))

theorem cut_spec (T : Tower a) (R : Real M) (n i : N M) :
    Machine.Smallest (fun k => k = pow n ∨ Edge T R n i k 0) (cut T R n i) :=
  min_spec (fun y => (y.eq (Num.const _)).or
    (edgeD (Num.const _) (Num.const _) y (Num.const _))) ⟨_,.inl rfl⟩

theorem cut_le (w : k = pow n ∨ Edge T R n i k 0) : cut T R n i ≤ k :=
  (total _ _).resolve_right fun h => (cut_spec T R n i).2 _ h w

theorem cut_bound (T : Tower a) (R : Real M) (n i : N M) : cut T R n i ≤ pow n :=
  cut_le (.inl rfl)

theorem below_cut (u : Good a R) (h : k < cut T R n i) : Edge T R n i k 1 :=
  (edge_cover u T n i k).resolve_left fun w => nlt (cut_le (.inr w)) h

theorem le_cut (u : Good a R) (v : k < pow n) (h : Edge T R n i k 1) : k ≤ cut T R n i := by
  apply (total _ _).resolve_right
  intro w
  rcases (cut_spec T R n i).1 with t|t
  · rw [t] at w
    exact nlt (.inr v) w
  exact edge_order u w v t h

end RR.Internal.Representation
