import RR.ModelCubeLowReply
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

variable {R U : Real M} {L : Fn M} {C : N M → N M → Prop}

theorem score_mono (v : SeqDef M C) (u : Inside f) (w : Inside g)
    (e : ∀ i, f i ≤ g i) (h n : N M) : score C h n f ≤ score C h n g := by
  have b (i x : N M) : times x (f i) ≤ times x (g i) := by
    rw [times_comm,times_comm x];exact times_mono (e _) _
  apply sum_mono _ (b _ _)
  apply sum_sub (weighted_rows v u _) (weighted_rows v w _)
  intro i _
  have y {a : Fn M} (z : Inside a) : Inside (weighted C a i) :=
    graph_exists (weightedD v z (Num.const _) (Num.norm (V.root M)))
  exact sum_sub (y u) (y w) (fun j _ => b j _)

def cost (f : Fn M) (j y : N M) :=
  score (clipped (lo y) (height y)) (height y) (pow (width y)) (mask_value f j 0)

theorem cost_bound (u : Brackets f) (s : Covered (record f) w n) (y : N M) :
    cost f n y ≤ payoff y w := by
  apply score_mono (clippedD _ _) (mask_value_in u.inside _ _) (flag_in _)
  intro k
  unfold mask_value
  split
  · rename_i a
    rw [flag_plateau u s a,pow,stretch_zero]
    exact refl _
  exact zle _

theorem cheap_reply (v : FixedPoint (lawMap baseTape o) g) (u : Brackets f)
    (r : Affordable (record f) (record g) e (S t) n)
    (h : Hits o (record g) e) :
    ∃ y, Fires o (record g) e y ∧ stretch (cost f n (lo y)) t < pow (scale (lo y)) := by
  obtain ⟨_,q⟩ := bounded_reply v h
  obtain ⟨w,a,b⟩ := r
  obtain ⟨y,_,d,c⟩ := q _ _ b
  exact ⟨y,d,llt (stretch_mono _ (cost_bound u a _))
    (llt (by rw [stretch_s];exact leP _ _) c)⟩

def Defended (o : Op M) (B : Real M) (f : Fn M) (L : Fn M) (V : N M → Real M) :=
  ∀ m j p a, a < pow p → Radius.Ceiling (V m) (L m) j (plus (precision m) p) a →
    ∀ e, e < L m → Hits o B e →
      ∃ y, Fires o B e y ∧ stretch (cost f j (lo y)) (precision m) < pow (scale (lo y))

theorem priced_rounding (v : FixedPoint (lawMap baseTape o) g) (u : Brackets f)
    (c : Cube f) (z : Below (record f) R) (high : ¬Below (record f) (record g))
    (low : Below (record g) (record f)) (p : Computes (Null M) L)
    (b : law baseTape U = record g) :
    ∃ (q : Op M) (E T : Real M) (V : N M → Real M), Small E ∧
      (∀ x, ¬AllOpen E x → Single (focus q) R x) ∧ Saving f L precision V R T q ∧
      Defended o (record g) f L V := by
  obtain ⟨q,E,T,h,d,a⟩ := rounded_plateaus v u c z high low p
  let V := fun m => Classical.choose (priced_exists (record f) (record g) U m)
  have s (m) : Priced (record f) (record g) U m (V m) :=
    Classical.choose_spec (priced_exists _ _ _ _)
  refine ⟨q,E,T,V,h,d,fun m => ?_,fun m j k a p y e r t =>
    cheap_reply v u (guard_necessary (s m) y p e r) t⟩
  obtain ⟨j,t,w⟩ := a m
  refine ⟨j,S 1,S 1,depth_large _,fun e r i => ?_,w⟩
  have s₀ := s m
  have y := t e r
  rw [← b] at s₀ y
  exact guard_price s₀ y i

end RR.Internal.Cubical
