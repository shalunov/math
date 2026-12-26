import IU822ZF
import IU822Code
import IU822RealizeBase

/-!
Internal products and function spaces. All bounding sets are obtained inside
the structure from the pairing, union and power set axioms.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language
universe u
variable {M : Type u} [L.Structure M]

theorem zf_orderedPair (h : M ⊨ zf) (a b : M) : ∃ p : M, orderedPair p a b := by
  obtain ⟨s, hs⟩ := zf_pairing h a a
  obtain ⟨t, ht⟩ := zf_pairing h a b
  obtain ⟨p, hp⟩ := zf_pairing h s t
  exact ⟨p, s, t, hs, ht, hp⟩

theorem zf_pairSet_unique (h : M ⊨ zf) {a b x y : M}
    (hx : pairSet x a b) (hy : pairSet y a b) : x = y :=
  zf_extensionality h x y (fun z => (hx z).trans (hy z).symm)

theorem zf_orderedPair_unique (h : M ⊨ zf) {a b x y : M}
    (hx : orderedPair x a b) (hy : orderedPair y a b) : x = y := by
  obtain ⟨s, t, hs, ht, hx'⟩ := hx
  obtain ⟨s', t', hs', ht', hy'⟩ := hy
  have es := zf_pairSet_unique h hs hs'
  have et := zf_pairSet_unique h ht ht'
  subst s' t'
  exact zf_pairSet_unique h hx' hy'

theorem zf_binaryUnion (h : M ⊨ zf) (a b : M) :
    ∃ c : M, ∀ x, mem x c ↔ mem x a ∨ mem x b := by
  obtain ⟨p, hp⟩ := zf_pairing h a b
  obtain ⟨c, hc⟩ := zf_union h p
  refine ⟨c, fun x => (hc x).trans ?_⟩
  constructor
  · rintro ⟨u, hu, hxu⟩
    rcases (hp u).mp hu with rfl | rfl
    · exact Or.inl hxu
    · exact Or.inr hxu
  · rintro (ha | hb)
    · exact ⟨a, (hp _).mpr (Or.inl rfl), ha⟩
    · exact ⟨b, (hp _).mpr (Or.inr rfl), hb⟩

theorem zf_insert (h : M ⊨ zf) (x a : M) :
    ∃ b : M, ∀ z, mem z b ↔ mem z a ∨ z = x := by
  obtain ⟨s, hs⟩ := zf_pairing h x x
  obtain ⟨b, hb⟩ := zf_binaryUnion h a s
  exact ⟨b, fun z => (hb z).trans (or_congr Iff.rfl ((hs z).trans or_self_iff))⟩

theorem zf_productBound (h : M ⊨ zf) (a b : M) :
    ∃ d : M, ∀ p x y, mem x a → mem y b → orderedPair p x y → mem p d := by
  obtain ⟨c, hc⟩ := zf_binaryUnion h a b
  obtain ⟨u, hu⟩ := zf_power h c
  obtain ⟨d, hd⟩ := zf_power h u
  refine ⟨d, ?_⟩
  rintro p x y hx hy ⟨s, t, hs, ht, hp⟩
  have hxc := (hc x).mpr (Or.inl hx)
  have hyc := (hc y).mpr (Or.inr hy)
  refine (hd p).mpr (fun q hq => (hu q).mpr ?_)
  intro z hz
  rcases (hp q).mp hq with rfl | rfl
  · rcases (hs z).mp hz with rfl | rfl <;> exact hxc
  · rcases (ht z).mp hz with rfl | rfl
    · exact hxc
    · exact hyc

theorem zf_graphBound (h : M ⊨ zf) (a b : M) :
    ∃ c : M, ∀ f, graph f a b → mem f c := by
  obtain ⟨d, hd⟩ := zf_productBound h a b
  obtain ⟨c, hc⟩ := zf_power h d
  refine ⟨c, fun f hf => (hc f).mpr ?_⟩
  intro p hp
  obtain ⟨x, y, hx, hy, hxy⟩ := hf.1 p hp
  exact hd p x y hx hy hxy

theorem zf_isTwo_unique (h : M ⊨ zf) {s t : M} (hs : isTwo s) (ht : isTwo t) : s = t :=
  zf_extensionality h s t (fun x => (hs x).trans (ht x).symm)

theorem zf_binaryCarrier (h : M ⊨ zf) : ∃ B : M, ∀ x, mem x B ↔ binary x := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨t, ht⟩ := zf_isTwo h
  obtain ⟨c, hc⟩ := zf_graphBound h w t
  have hdef : (Set.univ : Set M).Definable₁ L {x | binary x} :=
    Code.parameters (M := M) (n := 0) (k := 1) (Code.dbinary (Sum.inr 0 : Fin 0 ⊕ Fin 1)) Fin.elim0
  obtain ⟨B, hB⟩ := zf_separation h c hdef
  refine ⟨B, fun x => (hB x).trans ⟨And.right, fun hx => ⟨?_, hx⟩⟩⟩
  obtain ⟨w', t', hw', ht', hg⟩ := hx
  have ew := zf_omega_unique h hw hw'
  have et := zf_isTwo_unique h ht ht'
  subst w' t'
  exact hc x hg

theorem zf_baireCarrier (h : M ⊨ zf) : ∃ B : M, ∀ x, mem x B ↔ baire x := by
  obtain ⟨w, hw⟩ := zf_omega h
  obtain ⟨c, hc⟩ := zf_graphBound h w w
  have hdef : (Set.univ : Set M).Definable₁ L {x | baire x} :=
    Code.parameters (M := M) (n := 0) (k := 1) (Code.dbaire (Sum.inr 0 : Fin 0 ⊕ Fin 1)) Fin.elim0
  obtain ⟨B, hB⟩ := zf_separation h c hdef
  refine ⟨B, fun x => (hB x).trans ⟨And.right, fun hx => ⟨?_, hx⟩⟩⟩
  obtain ⟨w', hw', hg⟩ := hx
  have ew := zf_omega_unique h hw hw'
  subst w'
  exact hc x hg

end IU822Internal
