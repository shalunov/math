import RR.ModelMixtureGap
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

variable {B V : Real M} {q : Op M} {u : Fn M}

theorem marked_cap (f : Fn M) (j t k : N M) : mask_value f j t k ≤ pow t := by
  unfold mask_value
  split
  · exact refl _
  exact zle _

theorem mesh_high (v : Inside u) (y : Inside f) (z : Inside g)
    (bad : FailsMesh B q f g u V k n m h d j₀ l)
    (e : MeshPoint (testRow B q f g k n m h) (plus d n) h (mesh m) x)
    (p : Responses (testRow B q f g k n m h) (plus d n) h (mesh m) x w)
    (i : N M) (t : i < lo w) :
    volume h (pow (plus d n)) < stretch (answerScore u (plus d n) h j₀ w i) (precision m) := by
  obtain ⟨c,s,o⟩ := p.2 i t
  have a := mesh_error (testRowD _ _ y z _ _ _ _) (fun _ _ h => h.1) e c s o
  have b := ((bad _ c s).resolve_left (nlt a)).1
  have q₀ := ball_score c v (mask_value_in v j₀ 0) (h:=h) (j₀:=j₀) (t:=0)
    (fun _ _ e => ite_eq_left e) (pow (plus d n))
  rw [stretch_zero] at q₀
  exact tll b (stretch_mono _ q₀)

theorem high_mixture (v : Inside u) (y : Inside f) (z : Inside g)
    (bad : FailsMesh B q f g u V k n m h d j₀ l)
    (e : MeshPoint (testRow B q f g k n m h) (plus d n) h (mesh m) x)
    (p : Responses (testRow B q f g k n m h) (plus d n) h (mesh m) x w)
    (q₀ : a < pow b) :
    times a (denominator (plus d n) h w) <
      stretch (mixture u (plus d n) h j₀ w) (plus (precision m) b) := by
  have h₀ := mass_pos (plus d n) h 0
  rw [stretch_zero] at h₀
  exact high_average (scores_in v _ _ _ _) (weights_in _) p.1
    (fun i t => .inr (mesh_high v y z bad e p i t)) h₀ q₀

/-- One strict threshold separates every clopen answer and every
integer-weight mixture from every supplied mass row. -/
def Gap (U : N M → N M → Prop) (f : Fn M) (V : Real M) (d h m j l : N M) :=
  ∃ k a b, k < pow (mesh m) ∧ MeshPoint U d h (mesh m) k ∧
    (∃ w, Responses U d h (mesh m) k w) ∧ a < pow b ∧
    Ceiling V l j (plus (precision m) b) a ∧
    ∀ w, Responses U d h (mesh m) k w →
      (∀ i, i < lo w → volume h (pow d) <
        stretch (answerScore f d h j w i) (precision m)) ∧
      times a (denominator d h w) < stretch (mixture f d h j w) (plus (precision m) b)

theorem uniform_gap (v : Inside u) (y : Inside f) (z : Inside g)
    (cap : Ceiling V l j₀ (plus (precision m) b) a) (q₀ : a < pow b)
    (bad : FailsMesh B q f g u V k n m h d j₀ l) :
    Gap (testRow B q f g k n m h) u V (plus d n) h m j₀ l := by
  obtain ⟨x,g₀,t,s,_⟩ := law_gap v y z cap q₀ bad
  exact ⟨x,a,b,g₀,t,s,q₀,cap,fun w p => ⟨mesh_high v y z bad t p,high_mixture v y z bad t p q₀⟩⟩

end RR.Internal.Energy
