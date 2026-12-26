import IU822RealChoice

/-! The two streams on the even and odd turns are actual internal binary
graphs. Both are formed by replacement on the entire internal omega. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code JoinProof CodeChoice
universe u
variable {M : Type u} [L.Structure M]

namespace SplitProof

def evenAt (x k v : M) : Prop := ∃ e, add k k e ∧ app x e v
def oddAt (x k v : M) : Prop := ∃ e o, add k k e ∧ succ e o ∧ app x o v

theorem devenAt {α : Type} (x k v : α) :
    Expressible (M := M) (fun a => evenAt (a x) (a k) (a v)) :=
  dex (dand (dadd (.inl k) (.inl k) (.inr ()))
    (dapp (.inl x) (.inr ()) (.inl v)))

theorem doddAt {α : Type} (x k v : α) :
    Expressible (M := M) (fun a => oddAt (a x) (a k) (a v)) :=
  dex (dex (dand (dadd (.inl (.inl k)) (.inl (.inl k)) (.inl (.inr ())))
    (dand (dsucc (.inl (.inr ())) (.inr ()))
      (dapp (.inl (.inl x)) (.inr ()) (.inl (.inl v))))))

theorem even_iff (h : M ⊨ zf) {k e : M} (he : add k k e) (x v : M) :
    evenAt x k v ↔ app x e v := by
  refine ⟨?_, fun hv => ⟨e, he, hv⟩⟩
  rintro ⟨i, hi, hv⟩
  exact zf_add_unique h hi he ▸ hv

theorem odd_iff (h : M ⊨ zf) {k e o : M} (he : add k k e) (ho : succ e o) (x v : M) :
    oddAt x k v ↔ app x o v := by
  refine ⟨?_, fun hv => ⟨e, o, he, ho, hv⟩⟩
  rintro ⟨i, j, hi, hj, hv⟩
  have eq := zf_add_unique h hi he
  subst i
  exact zf_succ_unique h hj ho ▸ hv

theorem binary_ext (h : M ⊨ zf) {r y : M} (hr : binary r) (hy : binary y)
    (he : ∀ i, nat i → ∀ b, app r i b ↔ app y i b) : r = y := by
  obtain ⟨_, _, hw, _, gr⟩ := hr
  obtain ⟨_, _, hu, _, gy⟩ := hy
  exact graph.ext h gr gy fun i b =>
    ⟨fun hb => (he i ((hw.mem_iff i).mp (app_typed gr hb).1) b).mp hb,
     fun hb => (he i ((hu.mem_iff i).mp (app_typed gy hb).1) b).mpr hb⟩

end SplitProof
open SplitProof

theorem zf_split (h : M ⊨ zf) {x : M} (hx : binary x) :
    ∃ a b, interleave x a b := by
  obtain ⟨w, t, hw, ht, gx⟩ := hx
  have da : (Set.univ : Set M).Definable₂ L
      {p | ∃ v, orderedPair p.2 p.1 v ∧ evenAt x p.1 v} :=
    parameters (M := M) (n := 1) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (devenAt (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (.inl (.inl 0)) (.inl (.inr 0)) (.inr ())))) ![x]
  have db : (Set.univ : Set M).Definable₂ L
      {p | ∃ v, orderedPair p.2 p.1 v ∧ oddAt x p.1 v} :=
    parameters (M := M) (n := 1) (k := 2)
      (dex (dand (dorderedPair (α := (Fin 1 ⊕ Fin 2) ⊕ Unit)
        (.inl (.inr 1)) (.inl (.inr 0)) (.inr ()))
        (doddAt (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (.inl (.inl 0)) (.inl (.inr 0)) (.inr ())))) ![x]
  have ta : ∀ k, mem k w → ∃! v, evenAt x k v := by
    intro k hk
    have hn := (hw.mem_iff k).mp hk
    obtain ⟨e, he⟩ := zf_add h hn hn
    exact (existsUnique_congr (even_iff h he x)).mpr
      (gx.2 e ((hw.mem_iff e).mpr (add_nat he).2.2))
  have tb : ∀ k, mem k w → ∃! v, oddAt x k v := by
    intro k hk
    have hn := (hw.mem_iff k).mp hk
    obtain ⟨e, he⟩ := zf_add h hn hn
    obtain ⟨o, ho⟩ := zf_succ h e
    exact (existsUnique_congr (odd_iff h he ho x)).mpr
      (gx.2 o ((hw.mem_iff o).mpr (nat.succ h (add_nat he).2.2 ho)))
  obtain ⟨a, ga, ha⟩ := replaceGraph h w t (evenAt x) da ta (by
    rintro _ _ _ ⟨_, _, hv⟩
    exact (app_typed gx hv).2)
  obtain ⟨b, gb, hb⟩ := replaceGraph h w t (oddAt x) db tb (by
    rintro _ _ _ ⟨_, _, _, _, hv⟩
    exact (app_typed gx hv).2)
  refine ⟨a, b, ⟨w,t,hw,ht,gx⟩, ⟨w,t,hw,ht,ga⟩, ⟨w,t,hw,ht,gb⟩, ?_⟩
  intro k hk
  obtain ⟨e, he⟩ := zf_add h hk hk
  obtain ⟨o, ho⟩ := zf_succ h e
  have hkw := (hw.mem_iff k).mpr hk
  exact ⟨e, o, he, ho, fun v =>
    ⟨((ha k v hkw).trans (even_iff h he x v)).symm,
     ((hb k v hkw).trans (odd_iff h he ho x v)).symm⟩⟩

theorem interleave.readsI_iff (h : M ⊨ zf) {x a b : M} (hx : interleave x a b)
    {r : M} (hr : binary r) : readsI x r ↔ r = a := by
  constructor
  · intro hs
    apply binary_ext h hr hx.2.1
    intro k hk v
    obtain ⟨i, hi, hrx⟩ := hs k hk
    obtain ⟨e, _, he, _, hav⟩ := hx.2.2.2 k hk
    have eq := zf_add_unique h hi he
    subst i
    exact (hrx v).symm.trans (hav v).1
  · rintro rfl k hk
    obtain ⟨e, _, he, _, hav⟩ := hx.2.2.2 k hk
    exact ⟨e, he, fun v => (hav v).1⟩

theorem interleave.readsII_iff (h : M ⊨ zf) {x a b : M} (hx : interleave x a b)
    {r : M} (hr : binary r) : readsII x r ↔ r = b := by
  constructor
  · intro hs
    apply binary_ext h hr hx.2.2.1
    intro k hk v
    obtain ⟨i, j, hi, hj, hrx⟩ := hs k hk
    obtain ⟨e, o, he, ho, hbv⟩ := hx.2.2.2 k hk
    have eq := zf_add_unique h hi he
    subst i
    have eq' := zf_succ_unique h hj ho
    subst j
    exact (hrx v).symm.trans (hbv v).2
  · rintro rfl k hk
    obtain ⟨e, o, he, ho, hbv⟩ := hx.2.2.2 k hk
    exact ⟨e, o, he, ho, fun v => (hbv v).2⟩

end IU822Internal
