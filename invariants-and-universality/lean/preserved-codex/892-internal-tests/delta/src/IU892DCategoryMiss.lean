import IU892DGrouped

/-! Countable intersections in the ordered prefix. At a fixed preceding
tuple, one internal sequence records all the exceptional sections.
The next point determines the same child tuple in every event. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.CategoryPrefix
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S Q W K g h v C T D' : M}

/-- Closure under a single sequence of exceptional sections at one tag. -/
def Closes (q c w : M) : Prop :=
  ∀ F, Graph F w → (∀ i a, Get F i a → Small q a c w) →
    ∃ e, Small q e c w ∧ ∀ i a, Get F i a → Sub a e

theorem closes_empty (Z : ZF M) (hw : Omega w) (ad : AD w)
    (hc : CantorSpace c w) (hem : EmptySet q) : Closes q c w := by
  intro F hF h
  obtain ⟨e,he,hm⟩ := meager_bound_seq Z hw ad hc hF
    (fun i a ha => ((h i a ha).resolve_right (fun u => u.1 hem)).2)
  exact ⟨e,.inl ⟨hem,he⟩,hm⟩

theorem unique_child (Z : ZF M) (hx : MapTo x n c)
    (ha : Child a x n y c) (hb : Child b x n y c) : a = b := by
  obtain ⟨j,hj,ga,hxa,hea⟩ := ha
  obtain ⟨k,hk,gb,hxb,heb⟩ := hb
  have e := BM.succ_eq Z hk hj
  subst k
  apply Z.mapExt ga.1 gb.1
  intro i hi u v hu hv
  rcases (hj i).mp hi with h | h
  · obtain ⟨l,hl⟩ := hx.total h
    exact (ga.single hu (BM.sub_read hxa hl)).trans (gb.single (BM.sub_read hxb hl) hv)
  · subst i
    exact (ga.single hu hea).trans (gb.single heb hv)

theorem misses (Z : ZF M) (hF : Graph F w) (x n c : M) :
    ∃ G, Graph G w ∧ ∀ i a b, Get F i a → Get G i b → Miss b a x n c := by
  obtain ⟨G,hG,he⟩ := Grouped.build Z w (fun e => ∃ a, Get (e (par F)) (e fstV) a ∧
    Miss (e sndV) a (e (par x)) (e (par n)) (e (par c)))
    (by apply D.ex; apply D.conj; apply D.Get; apply D.Miss) (by
      intro i hi
      obtain ⟨a,ha⟩ := hF.2.1 i hi
      obtain ⟨b,hb⟩ := Z.miss a x n c
      refine ⟨b,⟨a,ha,hb⟩,?_⟩
      rintro b' ⟨a',ha',hb'⟩
      have e := hF.2.2 _ _ _ ha' ha
      subst a'
      exact Z.ext fun y => (hb' y).trans (hb y).symm)
  change ∀ i b, Get G i b → ∃ a, Get F i a ∧ Miss b a x n c at he
  refine ⟨G,hG,fun i a b ha hb => ?_⟩
  obtain ⟨a',ha',h⟩ := he i b hb
  have e := hF.2.2 _ _ _ ha' ha
  subst a'
  exact h

/-- No simultaneous choice of children is needed. Outside the union
of the misses, a child for the first event belongs to all the events. -/
theorem step_meet (Z : ZF M) (hw : Omega w) (hP : Graph P l)
    (hq : Get P n q) (closed : Closes q c w) (hm : Succ m n)
    (hF : Graph F w) (hx : MapTo x n c)
    (h : ∀ i a, Get F i a → Step P a x n c w)
    (hB : ∀ r, MapTo r m c → (r ∈ₘ B ↔ ∀ i a, Get F i a → r ∈ₘ a)) :
    Step P B x n c w := by
  obtain ⟨G,hG,hmiss⟩ := misses Z hF x n c
  have small (i b : M) (hb : Get G i b) : Small q b c w := by
    obtain ⟨a,ha⟩ := hF.2.1 _ (hG.domain hb)
    obtain ⟨q',b',hq',hb',hs⟩ := h i a ha
    have eq := hP.2.2 _ _ _ hq' hq
    have eb : b' = b := Z.ext fun y => (hb' y).trans (hmiss i a b ha hb y).symm
    subst q' b'
    exact hs
  obtain ⟨e,he,hsub⟩ := closed G hG small
  obtain ⟨v,hv⟩ := Z.miss B x n c
  refine ⟨q,v,hq,hv,he.down ?_⟩
  intro y hy
  obtain ⟨hyc,hno⟩ := (hv y).mp hy
  by_contra hne
  apply hno
  have hit (i a : M) (ha : Get F i a) : ∃ r, Child r x n y c ∧ r ∈ₘ a := by
    obtain ⟨b,hb⟩ := hG.2.1 i (hF.domain ha)
    by_contra hn
    exact hne (hsub i b hb y ((hmiss i a b ha hb y).mpr ⟨hyc,hn⟩))
  obtain ⟨z,_,hzw⟩ := hw.1.1
  obtain ⟨a,ha⟩ := hF.2.1 _ hzw
  obtain ⟨r,hr,_⟩ := hit z a ha
  obtain ⟨k,hk,hmap,_⟩ := id hr
  have ek := BM.succ_eq Z hk hm
  subst k
  refine ⟨r,hr,(hB r hmap).mpr ?_⟩
  intro i a' ha'
  obtain ⟨r',hr',hmem⟩ := hit i a' ha'
  exact unique_child Z hx hr' hr ▸ hmem

#check closes_empty
#check step_meet
#print axioms closes_empty
#print axioms unique_child
#print axioms misses
#print axioms step_meet
end IU.SmallTests.CategoryPrefix
