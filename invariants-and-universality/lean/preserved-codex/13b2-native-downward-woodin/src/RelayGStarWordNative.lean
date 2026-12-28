import RelayInternalPrefixesNative
import RelayAuxiliaryArenaNative

set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom

/-- Delete the last position of a genuine internal finite word. The
length is the model's successor, not an external natural index. -/
theorem restrict_model_word {V : ZFCModel.{0}} {k t X : V.obj}
    (h : V.Map t (V.succ k) X) (s : V.sub k (V.succ k)) :
    ∃ p, V.Map p k X ∧
      ∀ i, V.mem i k → V.app p i = V.app t i := by
  obtain ⟨R,e⟩ := V.relate k X (V.env t)
    (fun q => V.atPair (q 2) (q 0) (q 1)) (by sets16410)
  change V.Rel k X R (V.atPair t) at e
  obtain ⟨m,mr⟩ := e.map (by
    intro i hi
    have h₀ := h.2 _ (s _ hi)
    exact ⟨V.app t i,h₀.1,h₀.2,
      fun y _ p => (map_at h p).symm⟩)
  exact ⟨R,m,fun i hi => (map_at h (mr i hi)).symm⟩

/-- Comparing the prefix uses the entire internal word, including
nonstandard positions of a countable non-ω-standard model. -/
theorem model_word_eq_of_eval {V : ZFCModel.{0}} {k a b X : V.obj}
    (ha : V.Map a k X) (hb : V.Map b k X)
    (e : ∀ i, V.mem i k → V.app a i = V.app b i) :
    a = b := by
  apply V.laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,_,_,rfl⟩ := ha.1 _ hz
    rw [e i hi]
    exact (hb.2 _ hi).2
  · intro hz
    obtain ⟨i,hi,_,_,rfl⟩ := hb.1 _ hz
    rw [← e i hi]
    exact (ha.2 _ hi).2

end IU13B2.Dyadic.InternalTree.Loom
