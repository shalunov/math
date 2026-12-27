import IU222FairOrbit

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine
variable {x r s b c : Real M} {f g : Fn M} {P : Real M → Prop}

theorem orbitD (x : Real M) (p : Region M P) : Region M (Orbit x P) := by
  intro Γ A r a
  let Q := fun z => ∀ u, Computes (bit x) (val M u) → Injects (val M u) →
    ∀ b, TLe b x → P (Action (val M u) b z)
  have d : D A (fun t => Q (r t)) := by
    apply D.all
    let f := FnV.rd (V.last A)
    apply D.imp (D.comp (FnV.fixed (bitIn x)) f)
    apply D.imp (injectsD f)
    apply allR
    let b := RV.view (V.last A.up)
    exact (D.TLe b (RV.const _)).imp (p (addD (reindexD f.up a.up.up) b))
  apply d.congr
  intro t
  refine ⟨?_,fun y u => y _⟩
  intro y f h
  obtain ⟨u,e⟩ := h.1.repr
  subst f
  exact y _ h

theorem orbit_self (h : Orbit x P r) : P r := by
  have a : Action (fun i => i) (tag 0) r = r := by
    apply Real.by_bit
    intro i
    rw [Action,zero_bit (by rw [tag_bit,ite_eq_right (lt0 _)]),
        reindex_bit (Computes.ident (o:=bit x)).1]
  exact a ▸ h _ Computes.ident (fun _ _ => id) _ (tag_le _ _)

theorem reindex_le (a : Computes (bit x) f) (v : TLe b x) :
    TLe (Reindex f b) x := (v.ap a).cong fun i => (reindex_bit a.1 b i).symm

theorem action_le (a : Computes (bit x) f) (v : TLe b x) (w : TLe r x) :
    TLe (Action f b r) x :=
  (xor_le _ _ _ (add_xor _ _)).trans (join_le (reindex_le a w) v)

theorem nested_action (a : Inside f) (d : Inside g) (r b c : Real M) :
    Action g c (Action f b r) =
    Action (fun i => f (g i)) (Action g c b) r := by
  have v : Inside (fun i => f (g i)) :=
    graph_exists ((FnV.fixed a).call ((FnV.fixed d).call (Num.norm (V.root M))))
  apply Real.by_bit
  intro i
  simp only [Action,add_bit,reindex_bit d,reindex_bit a,reindex_bit v]
  rcases bit_cases r (f (g i)) with q|q <;> rcases bit_cases b (g i) with e|e <;>
    rcases bit_cases c i with t|t <;> simp [q,e,t,nz,Ne.symm nz]

theorem orbit_preserved (h : Orbit x P r) (d : Computes (bit x) f)
    (inj : Injects f) (m : TLe b x) : Orbit x P (Action f b r) := by
  intro g a j c u
  rw [nested_action d.1 a.1]
  exact h _ (d.ap a) (fun i k e => j i k (inj _ _ e)) _ (action_le a u m)

theorem action_inverse (a : Inside f) (d : Inside g) (v : ∀ i, f (g i) = i)
    (r b : Real M) : Action g (Reindex g b) (Action f b r) = r := by
  apply Real.by_bit
  intro i
  rw [Action,add_bit,reindex_bit d,Action,add_bit,reindex_bit a,
    reindex_bit d,v]
  rcases bit_cases r i with h|h <;> rcases bit_cases b (g i) with t|t <;>
    simp [h,t,nz,Ne.symm nz]

theorem action_below (d : Computes (bit x) f) (m : TLe b x) (r : Real M) :
    TLe (join x (Action f b r)) (join x r) :=
  join_le (join_l _ _) (action_le (Computes.trans (join_l _ _) d)
    (m.trans (join_l _ _)) (join_r _ _))

theorem action_degree (d : Computes (bit x) f) (a : Computes (bit x) g)
    (v : ∀ i, f (g i) = i) (m : TLe b x) (r : Real M) :
    degree (join x r) = degree (join x (Action f b r)) := by
  have t := action_below a (reindex_le a m) (Action f b r)
  rw [action_inverse d.1 a.1 v] at t
  exact (degree_eq _ _).mpr ⟨t,action_below d m r⟩

/-- The null complement has an actual small code. The *event* is
closed under all the indicated actions, whether or not the chosen
cover of its complement has that symmetry. -/
theorem invariant_core (ad : AD M) (x : Real M) (p : Region M P) (h : AE M P) :
    Region M (Orbit x P) ∧ ConullOn (Orbit x P) ∧
    (∀ r, Orbit x P r → P r) ∧
    ∀ r, Orbit x P r → ∀ f, Computes (bit x) f → Injects f →
      ∀ b, TLe b x → Orbit x P (Action f b r) := by
  have d : Region M (Orbit x P) := orbitD x p
  exact ⟨d,conull_of_thin ad d ((raw_law ad d).mp (orbit_ae ad x p h)),
    fun _ => orbit_self,fun _ a _ e i _ j => orbit_preserved a e i j⟩

end IU222FO.Decode
