import IU863FiniteBoard
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Vote
open Masking Prefix
variable {U a b r s : Real M} {n h k m l t : N M}

theorem excess (p : Barrier M h k) : Excess M h k := by
  obtain ⟨U,b,z⟩ := p.resolve_right (fun ⟨T,m,y⟩ => Search.no_uncomputed M h T m y)
  obtain ⟨n,r⟩ := finite_loss z
  obtain ⟨m,l,v⟩ := width_all U (S (S (S (S k)))) h n
  obtain ⟨A,u⟩ := out_word U (S (S (S (S k)))) l
  obtain ⟨D,d⟩ := accept_word v
  obtain ⟨j,e⟩ := make_rule u d
  refine ⟨n,m,j,A,D,e,?_,?_⟩
  · have g : Out A (ev m) = stage U (S (S (S (S k)))) n :=
      funext (fun x => propext (u x))
    rw [g]
    exact ll (stretch_mono _ (size_mono (stageR _ _ _) (stageR _ _ _)
      _ (stage_mono l))) ((bound_iff _ _).mp b (ev m))
  have f : Miss D (ev m) n = Error U (S (S (S (S k)))) h n :=
    funext (fun _ => propext (not_congr (d _ (refl _) _ _)))
  rw [f]; exact r _ l

/-- The rule is a finite test. It enforces the same implication at
every full extension of the tested words. -/
theorem Rule.apply {A D : N M} (v : Rule h n t l A D) (i : N M) (w : i < n)
    (p : ¬Out A t a) (q : ¬Out A t b)
    (x : Many h (fun j => Accept D t i (move j a) (move j b))) :
    Accept D t (S i) a b := by
  let u := fun a : Real M => unword (Cyl a l)
  have d (a : Real M) : Agree a (u a) l := agreeCyl (unword_cyl (Cyl a l))
  have e (a : Real M) : Cyl (u a) t = Cyl a t := cyl_eq (back ((d a).mono v.1))
  have y (j : N M) (g : j < ev h) (a : Real M) :
      Cyl (move j (u a)) t = Cyl (move j a) t := cyl_eq (v.2.1 _ g _ _ (back (d a)))
  have z : Accept D t (S i) (u a) (u b) := by
    refine v.2.2.2 i w _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ?_ ?_ ?_
    · change ¬ Out A t (u a); rw [Out,e]; exact p
    · change ¬ Out A t (u b); rw [Out,e]; exact q
    apply x.map
    intro j g f
    change Accept D t i (move j (u a)) (move j (u b))
    rw [Accept,y j g,y j g]; exact f
  rwa [Accept,e,e] at z

end Vote

/-- No additional premise on the list, the regularity of sets, or
the action. A failure of decoding forces a finite counting violation
for every choice of branching number and accuracy. -/
theorem finite_excess_of_undecoded (M : Model.{u}) (ad : AD M)
    {n : N M} {G : M.obj} {C E : Real M} (v : Undecoded M n G C E) :
    ∀ h k : N M, Vote.Excess M h k :=
  fun h k => Vote.excess (split_undecoded M ad v h k)

theorem finite_excess_of_selector {f g : Real M → M.obj} {b c : Real M}
    (ad : AD M) (hf : DMap f) (ht : DegreeValued f) (hp : Push f)
    (above : ∀ x, TLe b x → Failure f x) (hg : DMap g) (s : AE (Success f g b c)) :
    ∀ h k : N M, Vote.Excess M h k := by
  obtain ⟨_,_,v⟩ := tables_of_selector ad hf ht hp above hg s
  exact fun h k => Vote.excess (Vote.split_tables v h k)

/-- The original reduction retains the same map and its fiber
constraints above every prescribed base. -/
theorem finite_excess_of_counterexample (M : Model.{u}) (bad : ¬IU863.Printed M) :
    AD M ∧ (∀ h k : N M, Vote.Excess M h k) ∧
      ∃ f : Real M → M.obj, DMap f ∧ DegreeValued f ∧ Push f ∧
        ∀ w : Real M, ∃ (b c : Real M) (W : M.obj),
          TLe w b ∧ (∀ x, TLe b x → Failure f x) ∧
          Masking.Constrained f W b c ∧ Masking.FailingTables M W := by
  obtain ⟨ad,v,u⟩ := split_counterexample M bad
  exact ⟨ad,fun h k => Vote.excess (v h k),u⟩

end IU863.Labels
end
