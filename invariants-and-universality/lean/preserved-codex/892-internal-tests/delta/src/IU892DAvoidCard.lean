import IU892DPairAppend

/-! Count subsets of internal finite ordinals by induction in the model.
Appending the greatest element gives a genuine CardAs bijection. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Avoid
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q : M}

theorem append_card (Z : ZF M) (hr : CardAs r b) (hs : Succ s r)
    (hi : ¬ i ∈ₘ b) (ha : ∀ j, j ∈ₘ a ↔ j ∈ₘ b ∨ j = i) : CardAs s a := by
  obtain ⟨f,hf,hfi,hfo⟩ := hr
  obtain ⟨g,hg⟩ := Pairing.extend Z f r i
  have hf' : MapTo f r a :=
    ⟨hf.1,fun _ j e => (ha j).mpr (.inl (hf.range e))⟩
  have read (j x : M) (h : Get g j x) : Get f j x ∨ j = r ∧ x = i := by
    obtain ⟨p,hp,hm⟩ := h
    rcases (hg p).mp hm with h | h
    · exact .inl ⟨p,hp,h⟩
    · exact .inr (hp.inj h)
  refine ⟨g,Pairing.extend_map Z hf' ((ha i).mpr (.inr rfl)) hs hg,?_,?_⟩
  · intro j k x hj hk
    rcases read _ _ hj with hj | ⟨ej,hx⟩ <;> rcases read _ _ hk with hk | ⟨ek,hx'⟩
    · exact hfi _ _ _ hj hk
    · exact (hi (hx' ▸ hf.range hj)).elim
    · exact (hi (hx ▸ hf.range hk)).elim
    · exact ej.trans ek.symm
  · intro x hx
    rcases (ha x).mp hx with h | h
    · obtain ⟨j,p,hp,hm⟩ := hfo x h
      exact ⟨j,p,hp,(hg p).mpr (.inl hm)⟩
    · subst x
      obtain ⟨p,hp⟩ := Z.op r i
      exact ⟨r,p,hp,(hg p).mpr (.inr hp)⟩

theorem card_subset (Z : ZF M) (hw : Omega w) (hd : d ∈ₘ w) (ha : Sub a d) :
    ∃ r, r ∈ₘ w ∧ CardAs r a := by
  suffices ∀ n, n ∈ₘ w → ∀ b, Sub b n → ∃ r, r ∈ₘ w ∧ CardAs r b from this d hd a ha
  refine hw.induct Z (fun e => ∀ b, Sub b (e arg) → ∃ r, r ∈ₘ e (param w) ∧ CardAs r b)
    ?_ ?_ ?_
  · apply D.all; apply D.imp; apply D.sub; apply D.ex
    apply D.conj; apply D.atom; apply D.CardAs
  · intro n hn b hb
    obtain ⟨z,hz,hzw⟩ := hw.1.1
    refine ⟨z,hzw,z,hz.map b,?_,fun i hi => (hn i (hb i hi)).elim⟩
    exact fun _ _ _ ⟨p,_,hp⟩ => (hz p hp).elim
  · intro i j _ hj ih a ha
    by_cases hi : i ∈ₘ a
    · obtain ⟨b,hb⟩ := Z.cut a (fun e => e arg ∈ₘ e (param i)) (by apply D.atom)
      change ∀ l, l ∈ₘ b ↔ l ∈ₘ a ∧ l ∈ₘ i at hb
      obtain ⟨r,hr,hcard⟩ := ih b (fun l h => ((hb l).mp h).2)
      obtain ⟨s,hs⟩ := Z.succ r
      refine ⟨s,hw.1.2 _ _ hr hs,append_card Z hcard hs
        (fun h => Z.irrefl i ((hb i).mp h).2) ?_⟩
      intro l
      constructor
      · intro h
        rcases (hj l).mp (ha l h) with e | e
        · exact .inl ((hb l).mpr ⟨h,e⟩)
        · exact .inr e
      · rintro (h|rfl)
        · exact ((hb l).mp h).1
        · exact hi
    · apply ih a
      intro l h
      exact ((hj l).mp (ha l h)).resolve_right fun e => hi (e ▸ h)

/-- Transport the inclusion of accepting position sets along the two
actual cardinal enumerations, retaining the index of each position. -/
theorem card_injection (Z : ZF M) (hr : CardAs r a) (hs : CardAs s b) (h : Sub a b) :
    ∃ f, MapTo f r s ∧ InjectiveOn f := by
  obtain ⟨g,hg,hgi,_⟩ := hr
  obtain ⟨k,hk,hki,hko⟩ := hs
  obtain ⟨f,hf,he⟩ := Z.makeMap r s (fun e => ∃ p, Get (e (par g)) (e fstV) p ∧
    Get (e (par k)) (e sndV) p) (by apply D.ex; apply D.conj; apply D.Get; apply D.Get)
    (by
      intro i hi
      obtain ⟨p,hp⟩ := hg.total hi
      obtain ⟨j,hj⟩ := hko p (h p (hg.range hp))
      refine ⟨j,⟨hk.1.domain hj,p,hp,hj⟩,?_⟩
      rintro l ⟨_,q,hq,hl⟩
      have e := hg.single hq hp
      subst q
      exact hki _ _ _ hl hj)
  change ∀ i j, Get f i j → ∃ p, Get g i p ∧ Get k j p at he
  refine ⟨f,hf,fun i j l hi hj => ?_⟩
  obtain ⟨p,hp,hl⟩ := he i l hi
  obtain ⟨q,hq,hl'⟩ := he j l hj
  have e := hk.single hl' hl
  subst q
  exact hgi _ _ _ hp hq

#check card_subset
#check card_injection
#print axioms append_card
#print axioms card_subset
#print axioms card_injection
end IU.SmallTests.Avoid
