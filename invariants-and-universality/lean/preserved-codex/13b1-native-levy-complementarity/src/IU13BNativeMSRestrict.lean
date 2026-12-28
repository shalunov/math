import IU13BNativeMSAllUltra

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def WordReindex (M : ZFCModel.{0}) (i f t a : M.obj) :=
  ∀ u, M.mem u i → M.app a u = M.app t (M.app f u)

theorem word_reindex_exists {i j k f t : M.obj}
    (hf : M.Map f i j) (ht : M.Map t j k) :
    ∃ a, M.Map a i k ∧ WordReindex M i f t a := by
  obtain ⟨R,r⟩ := M.relate i k (push f (M.env t))
    (fun q => ∃ b, M.atPair (q 2) (q 0) b ∧ M.atPair (q 3) b (q 1)) (by sets16410)
  change M.Rel i k R (fun u x => ∃ b, M.atPair f u b ∧ M.atPair t b x) at r
  obtain ⟨m,p⟩ := r.map (by
    intro u ui
    have fu := hf.2 _ ui
    have tu := ht.2 _ fu.1
    refine ⟨_,tu.1,⟨_,fu.2,tu.2⟩,?_⟩
    rintro y _ ⟨b,fb,tb⟩
    rw [←map_at hf fb] at tb
    exact (map_at ht tb).symm)
  refine ⟨R,m,fun u ui => ?_⟩
  obtain ⟨b,fu,tb⟩ := p _ ui
  rw [←map_at hf fu] at tb
  exact (map_at ht tb).symm

theorem word_reindex_relation {i j k f X Y : M.obj}
    (hf : M.Map f i j) (hX : ∀ t, M.mem t X ↔ M.Map t j k)
    (hY : ∀ t, M.mem t Y ↔ M.Map t i k) :
    ∃ P, M.Map P X Y ∧
      ∀ t, M.mem t X → WordReindex M i f t (M.app P t) := by
  obtain ⟨P,r⟩ := M.relate X Y (push i (M.env f))
    (fun q => ∀ u, M.mem u (q 2) → ∃ v b, M.atPair (q 3) u v ∧
      M.atPair (q 0) v b ∧ M.atPair (q 1) u b) (by sets16410)
  change M.Rel X Y P (fun t a => ∀ u, M.mem u i → ∃ v b, M.atPair f u v ∧
    M.atPair t v b ∧ M.atPair a u b) at r
  have equiv t a (tm : M.Map t j k) (am : M.Map a i k) :
      (∀ u, M.mem u i → ∃ v b, M.atPair f u v ∧
        M.atPair t v b ∧ M.atPair a u b) ↔ WordReindex M i f t a := by
    constructor
    · intro h u hu
      obtain ⟨v,b,fv,tb,ab⟩ := h _ hu
      rw [←map_at hf fv] at tb
      exact (map_at am ab).trans (map_at tm tb).symm
    · intro h u hu
      have fu := hf.2 _ hu
      exact ⟨_,_,fu.2,(tm.2 _ fu.1).2,by rw [←h _ hu]; exact (am.2 _ hu).2⟩
  obtain ⟨m,e⟩ := r.map (by
    intro t tx
    have mt := (hX _).mp tx
    obtain ⟨a,am,p⟩ := word_reindex_exists hf mt
    refine ⟨a,(hY _).mpr am,(equiv _ _ mt am).mpr p,?_⟩
    intro b bY hb
    have bm := (hY _).mp bY
    have hb' := (equiv _ _ mt bm).mp hb
    exact model_word_eq_of_eval bm am (fun u hu => (hb' _ hu).trans (p _ hu).symm))
  exact ⟨P,m,fun t tx =>
    (equiv _ _ ((hX _).mp tx) ((hY _).mp (m.2 _ tx).1)).mp (e _ tx)⟩

end IU13B1.Large
