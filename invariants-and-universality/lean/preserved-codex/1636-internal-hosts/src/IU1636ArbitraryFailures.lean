import IU1636SemigroupRow

/-! Cardinal-free test of the failure value. The ordinary models in
each ultrafilter need not have size at most Lambda. The argument uses
the two proved directions on the same product to descend these
counterexamples to the ordinal-sized names. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonGround LockedRows
variable {A : Type} [CompleteBooleanAlgebra A] {E : Theory A} {p : A}

def largeFailure (E : Theory A) (p : A) : Prop :=
  ∀ U : Ultra A, U.holds p → ¬ TripleLaw.{0} (active p E U)

theorem large_of_counter (h : Counter E p) : largeFailure E p := by
  intro U hu ht
  obtain ⟨Y⟩ := stalk h U hu
  exact Y.nz (ht Y.X Y.models Y.a Y.b Y.c)

theorem largeFailure.restrict (h : largeFailure E p) {q : A} (hq : q ≤ p) :
    largeFailure E q := by
  intro U hu hn
  exact h U (U.up hq hu) (fun S _ hs => hn S (fun w hw =>
    hs w (U.up (inf_le_inf_right _ hq) hw)))

theorem largeFailure.obtain (h : largeFailure E p) (hp : ⊥ < p) :
    Nonempty (∀ U : Ultra A, Fibre p E U) := by
  classical
  have ex (U : Ultra A) (hu : U.holds p) : Nonempty (Fibre p E U) := by
    have hn := h U hu
    unfold TripleLaw at hn
    push Not at hn
    obtain ⟨X,inst,hm,x,y,z,he⟩ := hn
    exact ⟨⟨X,inst,x,y,z,he,hm⟩⟩
  obtain ⟨W,hw⟩ := Ultra.through hp
  obtain ⟨Y⟩ := ex W hw
  have all (U : Ultra A) : Nonempty (Fibre p E U) := by
    by_cases hu : U.holds p
    · exact ex U hu
    · exact ⟨⟨Y.X,Y.inst,Y.a,Y.b,Y.c,Y.nz,fun _ hw => (hu (U.up inf_le_left hw)).elim⟩⟩
  exact ⟨fun U => Classical.choice (all U)⟩

def unboundedBad (E : Theory A) : A := ⨆ p : {p // largeFailure E p}, p.val

variable {P : Type} [Preorder P] {F : Table P} {e : Roster} {L : Ladder}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

theorem arbitrary_size (hc : SparseSpectrum.ClosedBelow nu P)
    (hp : Protects P V nu) (hg : GuessTruth B L) (hcc : IU1635.CC (Pair F e) lam)
    {W : Name D} (h : ModelData D L W) (E : Theory D) :
    bad E = unboundedBad E := by
  refine le_antisymm (iSup_le fun x => le_iSup_of_le ⟨x.val,large_of_counter x.property⟩ le_rfl)
    (iSup_le fun x => ?_)
  rw [← compl_compl (bad E),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  let p := x.val ⊓ (bad E)ᶜ
  by_contra hn
  have hq : ⊥ < p := lt_iff_le_not_ge.mpr ⟨bot_le,hn⟩
  obtain ⟨Y⟩ := (x.property.restrict inf_le_left).obtain hq
  obtain ⟨M,z,hm,hu⟩ := positive_host h.test h.square E
  obtain ⟨d,hd⟩ := address_book
  refine interval_bound (p := p) hc hp hg hcc h.powerNu
    (show #Unit ≤ lam from mk_le_aleph0.trans regular_lam.1)
    (fun _ => M.diagram d) (fun _ q _ => exclude hm.toLaws d q le_top) (fun s => ?_)
  obtain ⟨R⟩ := of_fibres Y L s
  obtain ⟨q,hq',hqp,f,hf,_⟩ := hu p hq inf_le_right _ _ R.model
  exact ⟨q,hq',hqp,(),transport R (hm.restrict le_top).toLaws hqp hf hd⟩

def checked (E : Set (Word × Word)) : Theory A := by
  classical
  exact fun w => if w ∈ E then ⊤ else ⊥

theorem checked_active (S : Set (Word × Word)) (U : Ultra A) (hu : U.holds p) :
    active p (checked S) U = S := by
  classical
  ext w
  change U.holds (p ⊓ checked S w) ↔ _
  by_cases hw : w ∈ S
  · simp [checked,hw,hu]
  · simp [checked,hw,U.bot]

theorem checked_row (E : Set (Word × Word))
    (hs : bad (checked E : Theory A) = unboundedBad (checked E))
    (hn : Negative (checked E : Theory A)) :
    (TripleLaw.{0} E → bad (checked E : Theory A) = ⊥) ∧
    (¬TripleLaw.{0} E → (external (checked E : Theory A)).Exact theta) := by
  constructor
  · intro ht
    rw [hs]
    refine bot_unique (iSup_le fun p => ?_)
    by_contra hp
    obtain ⟨U,hu⟩ := Ultra.through (lt_iff_le_not_ge.mpr ⟨bot_le,hp⟩)
    exact p.property U hu (by rwa [checked_active _ U hu])
  · intro ht
    apply hn.exact
    rw [hs]
    have hf : largeFailure (checked E : Theory A) ⊤ :=
      fun U hu => by rwa [checked_active _ U hu]
    exact top_unique (le_iSup_of_le ⟨⊤,hf⟩ le_rfl)

end IU.Model1636.Hosts.Semi
