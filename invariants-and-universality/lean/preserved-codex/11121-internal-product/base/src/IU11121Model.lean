import IU11121Aleph
/-! The full native ZFC structure of the forcing extension. Recompute
the three cardinal constants in the extension itself. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}
open IU16410.CohenRealization.BinaryNames (childBound childBound_has)
variable (A : Presentation R) {G : Set V.obj} (g : Generic R G)

theorem basic : Basic (target A g) :=
  ⟨fragment A g,fun a => (power A g a).choose_spec,infinity A g,
    Weak.weak_omega_card (fragment A g) (old_ordinal A g V.omega_card.1)
      (infinity A g),choice A g⟩

def expand (M : Sets.{0}) (a b k : M.obj) : Sets.{0} :=
  {M with omegaOne := a, omegaTwo := b, K := k}

theorem zfc_expansion {M : Sets.{0}} (L : Basic M) :
    ∃ a b k, (expand M a b k).ZFC := by
  obtain ⟨a,ha,ia⟩ := next_exists L (a := M.omega) ⟨L.om,.inl rfl⟩
  obtain ⟨b,hb,_⟩ := next_exists L ia
  obtain ⟨k,hk⟩ := aleph_exists L ha.1.1
  exact ⟨a,b,k,L.ext,L.empty_spec,L.pair_spec,L.union_spec,L.power_spec,L.infinity,
    L.foundation,L.separation,L.replacement,L.application,L.wellorder,ha,hb,hk⟩

noncomputable def extension : ZFCModel.{0} :=
  let e := zfc_expansion (basic A g)
  ⟨expand (target A g) e.choose e.choose_spec.choose e.choose_spec.choose_spec.choose,
    e.choose_spec.choose_spec.choose_spec⟩

theorem extension_countable [Countable V.obj] : Countable (extension A g).obj := by
  change Countable g.Domain
  exact Function.Surjective.countable (f := g.name) (fun x => as_name g x)

/-- The very same set model, literal internal name valuations and
the forcing truth equivalence for all formulas. -/
theorem extension_spec :
    (∀ a z, (extension A g).mem z (check A g a) ↔ ∃ x, V.mem x a ∧ check A g x = z) ∧
    Function.Injective (check A g) ∧
    (∀ z, (extension A g).mem z (filterObj A g) ↔ ∃ p ∈ G, check A g p = z) ∧
    (∀ x, ∃ τ, (extension A g).Val (filterObj A g) (check A g τ) x) ∧
    (∀ τ, (extension A g).Val (filterObj A g) (check A g τ) (g.name τ)) ∧
    (∀ s φ, Formula.holds (extension A g).mem (g.name ∘ s) φ ↔ Seen G (Forces R s φ)) :=
  ⟨old_members A g,check_injective A g,filter_mem A g,generated A g,literal_val A g,g.truth⟩

theorem in_filter (p : V.obj) : (extension A g).mem (check A g p) (filterObj A g) ↔ p ∈ G := by
  change g.mem (check A g p) (filterObj A g) ↔ p ∈ G
  apply (filter_mem A g _).trans
  exact ⟨fun ⟨_,h,e⟩ => check_injective A g e ▸ h, fun h => ⟨_,h,rfl⟩⟩

theorem presented_extension [Countable V.obj] {p : V.obj} (hp : R.valid p) :
    ∃ G, p ∈ G ∧ ∃ h : Generic R G, Countable (extension A h).obj ∧
      (extension A h).mem (check A h p) (filterObj A h) ∧
      (∀ x, ∃ τ, (extension A h).Val (filterObj A h) (check A h τ) x) ∧
      (∀ s φ, Formula.holds (extension A h).mem (h.name ∘ s) φ ↔ Seen G (Forces R s φ)) := by
  obtain ⟨U,h,m⟩ := generate R hp
  exact ⟨U,m,h,extension_countable A h,(in_filter A h p).mpr m,generated A h,h.truth⟩

end IU11121.Extension
