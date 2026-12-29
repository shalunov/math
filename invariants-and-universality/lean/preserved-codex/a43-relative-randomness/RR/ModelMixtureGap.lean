import RR.ModelLawMachine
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

variable {V B : Real M} {q : Op M} {u : Fn M}

/-- On a valid output mask the total machine returns exactly its
unclipped section weights. -/
theorem response_law (s : ∀ i w, U i w → Level h w)
    (p : Responses U d h r k w) (i : N M) (l : i < lo w) :
    let C := sectionAt (entries w i)
    let t := answerLaw (entries w i) h d
    lo t = plus (plus d h) h ∧
    plus (energy C h (pow d)) (lo (hi t)) = pow (lo t) ∧
    lo (hi (hi t)) = pow d ∧ ∀ i, i < pow d →
      lo (look (hi (hi t)) i) = h ∧ ∀ k, k < h →
      look (look (hi (hi t)) i) k = square (coefficient C i k) := by
  have e : clipped (entries w i) h = sectionAt (entries w i) :=
    funext fun a => funext fun y => propext
      ⟨And.right,fun v => ⟨s a y ((p.2 i l).2.1 _ _ v),v⟩⟩
  have h₀ := encoded_law (entries w i) h d
  rw [e] at h₀
  exact h₀

def Shortfall (U : N M → N M → Prop) (f : Fn M) (V : Real M)
    (d h r j l : N M) :=
  ∃ k, k < pow r ∧ MeshPoint U d h r k ∧ (∃ w, Responses U d h r k w) ∧
    ∀ w, Responses U d h r k w → ∀ e, e < l →
      ∃ a t, times a (denominator d h w) < stretch (mixture f d h j w) t ∧
        OpenMass.AtMost V (cp j e) t a

theorem law_gap (v : Inside u) (y : Inside f) (z : Inside g)
    (cap : Ceiling V l j₀ (plus (precision m) b) a) (q₀ : a < pow b)
    (bad : FailsMesh B q f g u V k n m h d j₀ l) :
    Shortfall (testRow B q f g k n m h) u V (plus d n) h (mesh m) j₀ l := by
  obtain ⟨x,g₀,t,s⟩ := missing_batch v y z cap q₀ bad
  refine ⟨x,g₀,t,responses_exist (testRowD _ _ y z _ _ _ _) (fun _ _ e => e.1) t,?_⟩
  intro w p e e₀
  apply Classical.byContradiction
  intro o
  exact s (for_batch v p e₀ (fun a b h k => o ⟨a,b,h,k⟩))

theorem rejected_query {Z b : Real M} {V : N M → Real M}
    (v : Rows Z (fun n => law b (V n)))
    (u : Shortfall U f (V m) d h r j₀ l) :
    ∃ k, k < pow r ∧ MeshPoint U d h r k ∧ (∃ w, Responses U d h r k w) ∧
      ∀ w, Responses U d h r k w → ∀ e, e < l →
        ∃ a t, times a (denominator d h w) < stretch (mixture f d h j₀ w) t ∧
          ¬ bit Z (cp m (compareAt (row (cp j₀ e)) 1 a t)) = 1 := by
  obtain ⟨k,l,t,y,z⟩ := u
  refine ⟨k,l,t,y,fun w p e h => ?_⟩
  obtain ⟨a,s,g,r⟩ := z w p e h
  exact ⟨a,s,g,fun c => (OpenMass.strict_mass _ _ _ _ _).mp ((v _ _).mp c) r⟩

end RR.Internal.Energy
