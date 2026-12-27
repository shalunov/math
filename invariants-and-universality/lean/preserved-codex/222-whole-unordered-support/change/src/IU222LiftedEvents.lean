import IU222ComponentAction
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T : N M → Real M → N M}

structure AlmostFixed (G : M.obj) (n b d : N M)
    (F : Real M → N M → N M → Prop) (Q : Real M → Prop) : Prop where
  coded : Flags M F
  part : Region M Q
  full : AE M Q
  first : ∀ r i, Q r → i < n → ∀ w, Level b w → ∀ s, Nonzero d s →
    (F r i (Cyl s d) ↔ F (change b w r) (mate G n r (change b w r) i) (Cyl s d))
  translate : ∀ r i, Q r → i < n → ∀ p, p < d → ∀ s, Nonzero d s →
    let t := shear b d p p 0 r
    F r i (Cyl s d) ↔ F t (mate G n r t i) (Cyl s d)
  skew : ∀ r i, Q r → i < n → ∀ p q, p < d → q < d → p ≠ q → ∀ s, Nonzero d s →
    let t := shear b d p q 0 r
    F r i (Cyl s d) ↔ F t (mate G n r t i) (Cyl (elementary p q s) d)

theorem decide_ae (ad : AD M) (o : Obstruction x n G C E)
    (g : Components G E n b d k T) (l : 0 < d)
    {Q : Real M → Prop} (a : AlmostFixed G n b d F Q) :
    ∃ H, LocalPred M H ∧ AE M (fun r => ∀ i, i < n → ∀ s, Nonzero d s →
      (F r i (Cyl s d) ↔ H (T i r))) := by
  obtain ⟨W,w,u⟩ := conull_of_thin ad a.part ((raw_law ad a.part).mp a.full)
  let J := fun r i t => Safe W r ∧ F r i t
  have m (r) (v : Safe W r) := u r (clear_good acts v)
  have f : FiniteSystem G E n b d J := by
    refine ⟨fun v i j => (clearD acts W v).and (a.coded v i j),?_,?_,?_⟩
    · intro r i _ y z t s h
      have e := (safe_iff W r (commandAt b 0 0 0 z)).symm
      rw [act_prefix] at e
      unfold J
      rw [← e]
      exact and_congr_right (fun v => a.first _ _ (m r v) y z t s h)
    · intro r i _ y p t s h
      have e := (safe_iff W r (commandAt b d p p 0)).symm
      rw [act_shear t t] at e
      dsimp only [J]
      rw [← e]
      exact and_congr_right (fun v => a.translate _ _ (m r v) y p t s h)
    intro r i _ y p q t h j s z
    have e := (safe_iff W r (commandAt b d p q 0)).symm
    rw [act_shear t h] at e
    dsimp only [J]
    rw [← e]
    exact and_congr_right (fun v => a.skew _ _ (m r v) y p q t h j s z)
  obtain ⟨H,y,t⟩ := g.decides J (finite_invariant o l f)
  refine ⟨H,y,?_⟩
  apply (t.both (safe_code ad w).1).imp
  intro r e i v s z
  exact (and_iff_right e.2).symm.trans (e.1 _ v s z)

end Directions
end IU222FO.Decode
