import CountableRK224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
variable {i j k : M.obj} {x : Real M}
macro "cone224" : tactic => `(tactic| repeat' first
  | with_reducible apply D.TLe | with_reducible apply D.allR
  | with_reducible apply definable_evaluated | with_reducible apply d_cone | fc1)

/-- The actual translated one-coordinate full cone. -/
def Common (M : Model.{u}) (b j : M.obj) (x : Real M) :=
  Typical M (single M j) fun t => TLe x (X M b t j)

theorem lower_null (hi : M.mem i I) (a : M.obj) (x : Real M) :
    Typical M I (fun r => ¬ TLe (X M a r i) x) := by
  apply Null.subset (frozen_diffuse hi (IU222FO.row M a i) (single_fin M (degree x))
    (single_degree ⟨x,rfl⟩))
  exact fun _ _ h => ⟨x,single_mem.mpr rfl,not_not.mp h⟩

theorem swap_avoid (ad : AD M) (c : CountableIn M I) (hi : M.mem i I) (a b j : M.obj) :
    Typical M I (fun r => ¬ Common M b j (X M a r i)) := by
  obtain ⟨J,cj,ne,l⟩ := spare c
  have s : M.sub I J := fun t h => (l t).mpr (.inl h)
  have h : Complement M J I (single M I) := by
    intro z; rw [l,single_mem]
    exact ⟨by rintro rfl; exact ⟨.inr rfl,ne⟩,fun e => e.1.resolve_left e.2⟩
  have u := (l I).mpr (.inr rfl)
  let P := fun r => ¬ TLe (X M a r i) (join (IU222FO.row M b j) (IU222FO.row M r I))
  have dP : D (base M) P := by unfold P X IU222FO.row; cone224
  have h' : IU222FO.Complement M J (single M I) I := by
    intro k; rw [single_mem,l]
    exact ⟨fun p => ⟨.inl p,fun e => ne (e ▸ p)⟩,fun g => g.1.resolve_right g.2⟩
  have w : Typical M J P := by
    apply (section_iff (sections_of_ad M ad) cj (fun _ e => ((h _).mp e).1) h' dP).mpr
    apply typical_all
    intro t _
    apply (lower_null hi a (join (IU222FO.row M b j) (IU222FO.row M t I))).imp
    intro r _ p
    unfold P X
    rw [splice_at (s i hi),splice_at u,ite_eq_left (single_mem.mpr rfl),
      ite_eq_right (show ¬ M.mem i (single M I) from fun q => ne ((single_mem.mp q) ▸ hi))]
    exact p
  apply ((section_iff (sections_of_ad M ad) cj s h dP).mp w).imp
  intro r _ p g
  have eq : Typical M (single M I) (fun t =>
      TLe (X M a r i) (join (IU222FO.row M b j) (IU222FO.row M t I))) := by
    let Q := fun z => TLe (X M a r i) (join (IU222FO.row M b j) z)
    have d : Region M Q := fun t => D.TLe (RV.const _) ((RV.const _).join t)
    exact (singleTape ad I d).mpr ((singleTape ad j d).mp g)
  have c₀ := finite_countable (single_fin M I)
  have both := typical_pair p eq
  have a₀ : ∃ t, P (splice M J I r t) ∧
      TLe (X M a r i) (join (IU222FO.row M b j) (IU222FO.row M t I)) :=
    byContradiction fun a => full_product c₀ (Null.subset both fun t _ _ l => a ⟨t,l⟩)
  obtain ⟨t,v,hv⟩ := a₀
  unfold P X at v
  rw [splice_at (s i hi),splice_at u,ite_eq_left hi,ite_eq_right ne] at v
  exact v hv

theorem forces (z : ZeroOne M) (b j : M.obj) (x : Real M) :
    Typical M (single M j) (fun t => TLe x (X M b t j) → Common M b j x) := by
  rcases z (finite_countable (single_fin M j)) (fun t => TLe x (X M b t j))
    (by unfold X IU222FO.row; cone224) (by
      intro r t _ _ f
      have hi : M.mem j (single M j) := single_mem.mpr rfl
      have u := congrArg (fun y => read M y j) (flip_draw f b)
      simp only [array_read (drawn _ _ _ _) hi] at u
      obtain ⟨l,p⟩ := (degree_eq _ _).mp u
      exact ⟨fun h => h.trans l,fun h => h.trans p⟩) with h|h
  · exact typical_all (fun _ _ _ => h)
  exact Null.subset h (fun r _ t => byContradiction (fun a => t (fun k => (a k).elim)))

end Joined224
