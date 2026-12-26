import CheckTruth

/-! Ordinary subset names for all ground sets in the published model.
The argument uses the actual generic, not an assumed truth predicate. -/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410
namespace NameProof
variable {M : ZFCModel.{u}}

theorem ordinary_graph (A P T τ : M.obj) :
    ∃ a, (∀ z, M.mem z a → ∃ x p, M.mem x A ∧ M.mem p P ∧ z = M.ordered x p) ∧
      ∀ x p, M.mem x A → M.mem p P → (M.atPair a x p ↔ RightRead M P T τ x p) := by
  have hf : FO M (fun s => ∃ x p, M.mem x (s 1) ∧ M.mem p (s 2) ∧
      s 0 = M.ordered x p ∧ RightRead M (s 2) (s 3) (s 4) x p) := by
    repeat' first | apply dRight | apply dmem | apply dord | apply dex | apply dand
  obtain ⟨a,ha⟩ := separate hf (push A (push P (push T fun _ => τ))) (bound M A P)
  refine ⟨a,?_,?_⟩
  · intro z hz
    obtain ⟨x,p,hx,hp,he,_⟩ := ((ha z).mp hz).2
    exact ⟨x,p,hx,hp,he⟩
  · intro x p hx hp
    constructor
    · intro h
      obtain ⟨x',p',_,_,he,hr⟩ := ((ha _).mp h).2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) he
      exact hr
    · intro h
      exact (ha _).mpr ⟨ordered_bound (M := M) hx hp, x,p,hx,hp,rfl,h⟩

theorem reads_valuation (E : CohenExtension.{u}) {A P τ : E.ground.obj}
    (hP : ∀ p, E.ground.mem p P ↔ E.ground.AddCondition p)
    {d v : E.extension.obj} (H : Eval E d v) (ha : Active E d τ) :
    ∃ a, (∀ z, E.ground.mem z a → ∃ x p, E.ground.mem x A ∧
      E.ground.AddCondition p ∧ z = E.ground.ordered x p) ∧
    ∀ x, E.ground.mem x A →
      (E.extension.mem (E.includeGround x) (ValAt E v τ) ↔ ∃ p, E.ground.AddCondition p ∧
        E.extension.mem (E.includeGround p) E.generic ∧ E.ground.atPair a x p) := by
  obtain ⟨D,hd,hpair⟩ := transitive_hull (M := E.ground) (E.ground.pair τ A)
  have ht : E.ground.mem τ D := hd _ hpair _ ((E.ground.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hA : E.ground.mem A D := hd _ hpair _ ((E.ground.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨T,fixed⟩ := fixed_exists hd P
  obtain ⟨a,hg,read⟩ := ordinary_graph (M := E.ground) A P T τ
  refine ⟨a,?_,?_⟩
  · intro z hz
    obtain ⟨x,p,hx,hp,he⟩ := hg _ hz
    exact ⟨x,p,hx,(hP _).mp hp,he⟩
  intro x hx
  have hxd := hd _ hA x hx
  rw [H.members ha]
  constructor
  · rintro ⟨ρ,r,hr,hρ,he⟩
    have hρd := child hd ht hρ
    obtain ⟨p,hp,hc⟩ := (check_truth (E := E) hP hd fixed H hρd (H.active ha hρ) hxd).mp he
    obtain ⟨q,hq,hrq,hpq⟩ := E.directed _ _ hr hp
    have hq' := cond (E := E) hP hq
    exact ⟨q,(hP _).mp hq',hq,(read _ _ hx hq').mpr
      ⟨ρ,r,cond (E := E) hP hr,hρ,hrq,
        strengthen fixed hρd hxd (cond (E := E) hP hp) hq' hpq hc⟩⟩
  · rintro ⟨q,hq,hgq,he⟩
    obtain ⟨ρ,r,hr,hρ,hrq,hc⟩ := (read _ _ hx ((hP _).mpr hq)).mp he
    exact ⟨ρ,r,E.weaker _ _ hgq ((hP _).mp hr) hrq,hρ,
      (check_truth (E := E) hP hd fixed H (child hd ht hρ) (H.active ha hρ) hxd).mpr ⟨q,hgq,hc⟩⟩

end NameProof

/-- Every subset of an old set has an ordinary name in the actual ground.
In fact the argument reads the trace on A of any extension object. -/
theorem ordinarySubsetNames_of_model (E : CohenExtension.{u}) : OrdinarySubsetNames E := by
  intro A y _
  obtain ⟨P,hP,_⟩ := E.size
  obtain ⟨τ,d,v,r,hd,ha,hg,rfl,hr⟩ := E.generated y
  exact NameProof.reads_valuation E (A := A) (τ := τ) hP
    (d := d) (v := v) ⟨hd,⟨r,hg⟩,hr⟩ ha

end IU16410
