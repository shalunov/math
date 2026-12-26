import InternalList16412

/-! The minimum uses internal index objects and internal comparisons.
An arbitrary family of Lean group codes is insufficient. HostList.graph
requires one set in the model indexing every displayed host code. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}}

abbrev Guests (N : ZFCModel.{u}) := GroupCode N → Prop
def unrestricted (N : ZFCModel.{u}) : Guests N := fun _ => True

/-- The published profile quantifies over internal finite subsets and
subgroups. Its central subgroup contains all commutators, has at most p
elements, and the exponent clause is on the entire guest. -/
def restricted (N : ZFCModel.{u}) (p : N.obj) : Guests N := fun G => ∃ θ, G.Profile θ p

def Covers (C : Guests M) (l k : M.obj) (L : HostList M) : Prop :=
  (∀ i, M.mem i L.index → M.Equinum (L.entry i).carrier k) ∧
  ∀ G : GroupCode M, M.AtMost G.carrier l → C G →
    ∃ i, M.mem i L.index ∧ ∃ f, Embedding G (L.entry i) f

/-- Both attainment and comparison against every competing family,
including those indexed by sets that are not initial ordinals. -/
def Minimum (C : Guests M) (l k q : M.obj) : Prop :=
  M.Card q ∧ (∃ L : HostList M, M.Equinum L.index q ∧ Covers C l k L) ∧
    ∀ L : HostList M, Covers C l k L → M.AtMost q L.index

def SpectrumAt (N : ZFCModel.{u}) (l q : N.obj) : Prop :=
  Minimum (unrestricted N) l N.K q ∧
    ∀ p, Prime N p → Minimum (restricted N p) l N.K q

variable {C : Guests M} {l k a b p : M.obj}

theorem minimum_unique (ha : Minimum C l k a) (hb : Minimum C l k b) : a = b := by
  obtain ⟨A,eA,cA⟩ := ha.2.1
  obtain ⟨B,eB,cB⟩ := hb.2.1
  rcases compare_ord (M := M) ha.1.1 hb.1.1 with h|h|h
  · exact h
  · exact (smaller (M := M) hb.1 h
      (trans (M := M) (hb.2.2 A cA) (small_of_equinum (M := M) eA))).elim
  · exact (smaller (M := M) ha.1 h
      (trans (M := M) (ha.2.2 B cB) (small_of_equinum (M := M) eB))).elim

theorem one_card (N : ZFCModel.{u}) : N.Card N.one := by
  have ho := ord_mem (M := N) N.omega_ord (N.laws.infinity.1.2 _ N.laws.infinity.1.1)
  refine ⟨ho,?_⟩
  intro a ha he
  obtain rfl := only_zero (M := N) ha
  obtain ⟨f,hf,_⟩ := sym_bound (M := N) he
  exact N.laws.empty_spec _ (hf.2 _ (zero_in_one N)).1

theorem positive (hl : M.InfiniteCard l) (hp : Prime M p)
    (inc : ∀ G, restricted M p G → C G)
    (A : HostList M) (hc : Covers C l k A) : M.AtMost M.one A.index := by
  obtain ⟨G,hG⟩ := trivial_profile (M := M) hp
  have hz : M.mem M.empty l := by
    rcases hl.2 with h|h
    · rw [h]; exact M.laws.infinity.1.1
    · exact hl.1.1.1 _ h _ M.laws.infinity.1.1
  have hle := trans (M := M) (small_of_equinum (M := M) hG.size)
    (single_bound (M := M) (fun _ => only_zero (M := M)) hz)
  obtain ⟨i,hi,_⟩ := hc.2 G hle (inc _ ⟨_,hG⟩)
  exact single_bound (M := M) (fun _ => only_zero (M := M)) hi

theorem small_minimum (hl : M.InfiniteCard l) (hp : Prime M p)
    (inc : ∀ G, restricted M p G → C G) (H : GroupCode M) (hs : M.Equinum H.carrier k)
    (univ : ∀ G : GroupCode M, M.AtMost G.carrier l → ∃ f, Embedding G H f) :
    Minimum C l k M.one := by
  have he : M.mem M.empty (oneHost H).index := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  refine ⟨one_card M,⟨oneHost H,?_,fun _ _ => hs,fun G hG _ => ⟨_,he,univ G hG⟩⟩,
    positive hl hp inc⟩
  exact antisymm (M := M) (single_bound (M := M) (x := M.empty)
    (fun _ h => ((M.laws.pair_spec _ _ _).mp h).elim id id) (zero_in_one M))
    (single_bound (M := M) (fun _ => only_zero (M := M)) he)

/-- Reindexing is itself realized by a single internal graph. -/
theorem reindex (A : HostList M) (hle : M.AtMost A.index a) (ne : ∃ x, M.mem x A.index)
    (hc : Covers C l k A) :
    ∃ B : HostList M, B.index = a ∧ Covers C l k B := by
  obtain ⟨g,hg,onto⟩ := onto_of_small (M := M) hle ne
  obtain ⟨f,X,hf,read⟩ := A.graph
  obtain ⟨r,hr⟩ := M.relate a X (push g (M.env f))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) x (s 1)) (by sets16410)
  obtain ⟨d,hd,he⟩ := select hr (fun i hi =>
    ⟨_,(hf.2 _ (hg.2 i hi).1).1,_,(hg.2 i hi).2,(hf.2 _ (hg.2 i hi).1).2⟩)
  have eq (i) (hi : M.mem i a) : M.app d i = (A.entry (M.app g i)).code := by
    obtain ⟨x,hx,h⟩ := he _ hi
    have hx' : M.app g i = x := map_at hg hx
    subst x
    exact (map_at hf h).symm.trans (read _ (hg.2 _ hi).1)
  let B : HostList M := ⟨a,fun i => A.entry (M.app g i),d,X,hd,eq⟩
  refine ⟨B,rfl,fun _ hi => hc.1 _ (hg.2 _ hi).1,?_⟩
  intro G hG h
  obtain ⟨i,hi,hem⟩ := hc.2 G hG h
  obtain ⟨j,hj,rfl⟩ := onto _ hi
  exact ⟨j,hj,hem⟩

/-- Use precisely the exact-list omission supplied by §16.4.10. -/
theorem lower (hm : DiscreteOmission M) (hb : M.Next M.K b) (hi : M.InfiniteCard l)
    (hl : M.sub M.omegaTwo l) (hp : Prime M p)
    (inc : ∀ G, restricted M p G → C G) (A : HostList M) (hc : Covers C l M.K A) :
    M.AtMost b A.index := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,hf,_⟩ := positive hi hp inc A hc
  obtain ⟨B,he,hcov⟩ := reindex A (below_next (M := M) hb bad)
    ⟨_,(hf.2 _ (zero_in_one M)).1⟩ hc
  have eq : M.Equinum B.index M.K := by
    rw [he]
    exact antisymm (M := M) (M.refl_bound _) (M.refl_bound _)
  obtain ⟨S,profile,_,avoid⟩ := hm p hp B ⟨eq,hcov.1⟩
  obtain ⟨i,hmem,hem⟩ := hcov.2 S (trans (M := M) (small_of_equinum (M := M) profile.size)
    (sub_bound (M := M) hl)) (inc _ ⟨_,profile⟩)
  exact avoid i hmem hem

theorem large_minimum (E : CohenExtension.{u}) (hm : DiscreteOmission E.extension)
    {b l p : E.extension.obj} {C : Guests E.extension}
    (hb : E.extension.Next E.extension.K b) (hi : E.extension.InfiniteCard l)
    (hle : E.extension.sub l E.extension.K) (hl : E.extension.sub E.extension.omegaTwo l)
    (hp : Prime E.extension p) (inc : ∀ G, restricted E.extension p G → C G) :
    Minimum C l E.extension.K b := by
  obtain ⟨L,hL,sizes,cov⟩ := catalogue E hb
  have covers : Covers C l E.extension.K L :=
    ⟨sizes,fun G hG _ => cov G (trans (M := E.extension) hG (sub_bound (M := E.extension) hle))⟩
  have bottom := lower (M := E.extension) hm hb hi hl hp inc
  exact ⟨hb.1,⟨L,antisymm (M := E.extension) hL (bottom L covers),covers⟩,bottom⟩

theorem large_spectrum (E : CohenExtension.{u}) (hm : DiscreteOmission E.extension)
    {b l : E.extension.obj} (hb : E.extension.Next E.extension.K b)
    (hi : E.extension.InfiniteCard l) (hle : E.extension.sub l E.extension.K)
    (hl : E.extension.sub E.extension.omegaTwo l) :
    SpectrumAt E.extension l b :=
  ⟨large_minimum E hm hb hi hle hl (p := E.extension.two) (.inl rfl) (fun _ _ => trivial),
    fun _ hp => large_minimum E hm hb hi hle hl hp (fun _ h => h)⟩

end IU16410.Spectrum
