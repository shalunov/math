import IUActualSurvivalSyntax

/-! Internal recognition of hereditary names. Certificates mention just the carrier
and actual pairs. A transitive cover bounds the search for certified subnames. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open IUActualGroundForcing ZFSet

universe u

/-- A closed roster, containing the root, with no malformed entries. -/
def Name (M C τ : ZFSet.{u}) : Prop :=
  ∃ S ∈ M, τ ∈ S ∧ ∀ t ∈ S, ∀ e ∈ t, ∃ σ ∈ S, ∃ p ∈ C, e = pair σ p

theorem name_sound {M : ZFSet.{u}} (P : InternalForcing M) {τ : ZFSet.{u}}
    (h : Name M P.carrier τ) : HereditaryName P τ := by
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    obtain ⟨S, hS, hτ, closed⟩ := h
    apply (hereditaryName_iff P τ).mpr
    intro e he
    obtain ⟨σ, hσ, p, hp, rfl⟩ := closed τ hτ e he
    exact ⟨σ, ⟨p, hp⟩, rfl, ih σ (child_rank he) ⟨S, hS, hσ, closed⟩⟩

/-- Children of any certified name are certified using its very roster. -/
theorem name_child {M C σ τ p : ZFSet.{u}} (h : Name M C τ) (he : pair σ p ∈ τ) :
    Name M C σ := by
  obtain ⟨S, hS, hτ, closed⟩ := h
  obtain ⟨a, ha, q, _, eq⟩ := closed τ hτ _ he
  exact ⟨S, hS, (pair_inj.mp eq).1.symm ▸ ha, closed⟩

/-- Separation on a transitive cover supplies a single candidate for all the
descendants, simultaneously. Only the new root can require adjoining. -/
theorem name_complete {M : ZFSet.{u}} (P : InternalForcing M) (B : CheckFragment M)
    (sep : ∀ T ∈ M, ∃ D ∈ M, ∀ z ∈ M, z ∈ D ↔ z ∈ T ∧ Name M P.carrier z)
    {τ : ZFSet.{u}} (hτ : τ ∈ M) (h : HereditaryName P τ) :
    Name M P.carrier τ := by
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    obtain ⟨T, hT, τT, down⟩ := transitiveCover P B hτ
    obtain ⟨D, hD, spec⟩ := sep T hT
    have child {σ t p : ZFSet.{u}} (ht : t ∈ T) (he : pair σ p ∈ t) : σ ∈ T :=
      down _ (down _ (down _ ht _ he) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)
    refine ⟨D ∪ {τ}, B.toGroundBase.union hD (B.toGroundBase.singleton hτ),
      mem_union.mpr (.inr (mem_singleton.mpr rfl)), ?_⟩
    intro t ht e he
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨tT, valid⟩ := (spec t (P.down hD ht)).mp ht
      obtain ⟨σ, p, rfl, _⟩ := (hereditaryName_iff P t).mp (name_sound P valid) _ he
      have σT := child tT he
      exact ⟨σ, mem_union.mpr (.inl ((spec σ (P.down hT σT)).mpr
        ⟨σT, name_child valid he⟩)), p.val, p.prop, rfl⟩
    · obtain rfl := mem_singleton.mp ht
      obtain ⟨σ, p, rfl, hσ⟩ := (hereditaryName_iff P _).mp h _ he
      have σT := child τT he
      have σM := P.down hT σT
      exact ⟨σ, mem_union.mpr (.inl ((spec σ σM).mpr
        ⟨σT, ih σ (child_rank he) σM hσ⟩)), p.val, p.prop, rfl⟩

/-- The name test has only two inputs. All roster, entry and coordinate
variables are bound within the original membership language. -/
theorem DP.name {I : Type} {C t : Fn.{u} I} (hc : DF C) (ht : DF t) :
    DP (I := I) (fun W v => Name W.X (C W v) (t W v)) := by
  have S := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have a := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have e := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have σ := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have p := DF.var.{u} (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  apply DP.exM (fun W v R => t W v ∈ R ∧ ∀ u ∈ R, ∀ z ∈ u, ∃ x ∈ R,
    ∃ q ∈ C W v, z = pair x q)
  refine (ht.up.mem S).and ?_
  apply DP.ball S (fun W v u => ∀ z ∈ u, ∃ x ∈ (v (.inr 0)).val,
    ∃ q ∈ C W (v ∘ Sum.inl), z = pair x q)
  apply DP.ball a (fun W v z => ∃ x ∈ (v (.inl (.inr 0))).val,
    ∃ q ∈ C W (v ∘ Sum.inl ∘ Sum.inl), z = pair x q)
  apply DP.bex S.up.up (fun W v x => ∃ q ∈ C W (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl),
    (v (.inr 0)).val = pair x q)
  apply DP.bex hc.up.up.up.up (fun _ v q =>
    (v (.inl (.inr 0))).val = pair (v (.inr 0)).val q)
  exact e.up.up.eq (σ.up.pair p)

theorem name_iff {W : Arena.{u}} (P : InternalForcing W.X) (S : Schemes W)
    (B : CheckFragment W.X) {τ : ZFSet.{u}} (hτ : τ ∈ W.X) :
    Name W.X P.carrier τ ↔ HereditaryName P τ := by
  refine ⟨name_sound P, name_complete P B ?_ hτ⟩
  intro T hT
  exact S.separate (I := Fin 1) (fun U v z => Name U.X (v 0).val z)
    (DP.name (DF.var (I := Fin 1 ⊕ Fin 1) (.inl 0)) (DF.var (I := Fin 1 ⊕ Fin 1) (.inr 0)))
    (fun _ => ⟨_, P.carrier_mem⟩) hT

end IU.CardinalFoundation.Survival
