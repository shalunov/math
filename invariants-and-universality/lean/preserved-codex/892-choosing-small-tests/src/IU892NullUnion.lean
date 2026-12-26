import IU892CylinderCuts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c mu a b t f n : X}
variable (Z : ZF X) (hw : Omega w) (hm : Probability mu c w)

theorem null_avoid (hm : Probability mu c w) (ha : NullBorel mu a c w) {i j : X} :
    ¬ PositiveAt mu a i j := by
  obtain ⟨_,_,hmap,_⟩ := hm
  obtain ⟨_,v,hv,hz⟩ := ha
  rintro ⟨t,ht,p,_,hp⟩
  exact hz p (hmap.2.2 _ _ _ ht hv ▸ hp)

include Z hw hm in
theorem null_sub (ha : BorelSet a c w) (hb : NullBorel mu b c w)
    (h : Sub a b) : NullBorel mu a c w :=
  null_of_budgets Z hw hm ha fun _ _ _ _ _ v =>
    null_avoid hm hb (hm.mono Z hw ha hb.1 h v)

include Z hw hm in
theorem null_join (ha : NullBorel mu a c w) (hb : NullBorel mu b c w)
    (h : JoinSet t a b) : NullBorel mu t c w := by
  obtain ⟨e,he⟩ := Z.diff t a
  have ht := BorelSet.join h ha.1 hb.1
  have hn := null_sub Z hw hm (ht.relative_diff Z ha.1 he) hb
    (fun x hx => ((h x).mp ((he x).mp hx).1).resolve_left ((he x).mp hx).2)
  obtain ⟨r,hr,hr'⟩ := matching_of_null_gap Z hw hm ha.1 ht
    (fun x hx => (h x).mpr (.inl hx)) he hn
  obtain ⟨_,_,hmap,_⟩ := hm
  obtain ⟨_,v,hv,hz⟩ := ha
  exact ⟨ht,r,hr',hmap.2.2 _ _ _ hv hr ▸ hz⟩

include Z hw hm in
theorem stage_null (hf : Graph f w) (h : ∀ i a, Get f i a → NullBorel mu a c w)
    (hb : NullBorel mu b c w) (hn : n ∈ₘ w) :
    ∃ t, NullBorel mu t c w ∧ Stage t b f n := by
  refine hw.induct Z (fun e => ∃ t, NullBorel (e (param mu)) t (e (param c)) (e (param w)) ∧
    Stage t (e (param b)) (e (param f)) (e arg))
    (by apply D.ex; apply D.conj; apply D.NullBorel; apply stageD) ?_ ?_ n hn
  · intro z hz
    refine ⟨b,hb,fun x => ⟨Or.inl,?_⟩⟩
    rintro (hx | ⟨k,_,hk,_⟩)
    · exact hx
    · exact (hz k hk).elim
  · rintro i j hi hj ⟨t,ht,r⟩
    obtain ⟨a,ha⟩ := hf.2.1 i hi
    obtain ⟨v,hv⟩ := Z.join t a
    refine ⟨v,null_join Z hw hm ht (h _ _ ha) hv,?_⟩
    change Stage v b f j
    change Stage t b f i at r
    intro x
    rw [hv x,r x]
    constructor
    · rintro ((hx | ⟨k,p,hk,hp,hx⟩) | hx)
      · exact .inl hx
      · exact .inr ⟨k,p,(hj k).mpr (.inl hk),hp,hx⟩
      · exact .inr ⟨i,a,(hj i).mpr (.inr rfl),ha,hx⟩
    · rintro (hx | ⟨k,p,hk,hp,hx⟩)
      · exact .inl (.inl hx)
      rcases (hj k).mp hk with hk | e
      · exact .inl (.inr ⟨k,p,hk,hp,hx⟩)
      · subst k
        exact .inr (hf.2.2 _ _ _ hp ha ▸ hx)

/- Internal countable subadditivity at zero from the supplied internal
continuity axiom. All finite unions are indexed by the model's omega. -/
include Z hw hm in
theorem null_sequence (hf : Graph f w) (h : ∀ i a, Get f i a → NullBorel mu a c w)
    (ht : SeqUnion t f w) : NullBorel mu t c w := by
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨b,hb⟩ := hf.2.1 z hz
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨g,hg,k⟩ := Z.makeMap w s (fun e =>
    Stage (e sndV) (e (par b)) (e (par f)) (e fstV) ∧
      NullBorel (e (par mu)) (e sndV) (e (par c)) (e (par w)))
    (by apply D.conj; apply stageD; apply D.NullBorel) (by
      intro n hn
      obtain ⟨u,hu,se⟩ := stage_null Z hw hm hf h (h _ _ hb) hn
      refine ⟨u,⟨(hs _).mpr hu.1.1,se,hu⟩,?_⟩
      rintro v ⟨_,hv,_⟩
      exact Z.ext fun x => (hv x).trans (se x).symm)
  change ∀ n v, Get g n v → Stage v b f n ∧ NullBorel mu v c w at k
  have inc : Increasing g := by
    intro i j u v ij a d x hx
    apply ((k j v d).1 x).mpr
    rcases ((k i u a).1 x).mp hx with h | ⟨l,m,e,r,y⟩
    · exact .inl h
    · exact .inr ⟨l,m,hw.transitive Z (hg.1.domain d) _ ij _ e,r,y⟩
  have he : SeqUnion t g w := by
    intro x
    rw [ht x]
    constructor
    · rintro ⟨i,u,hi,a,hu⟩
      obtain ⟨j,hj⟩ := Z.succ i
      have jw := hw.1.2 _ _ hi hj
      obtain ⟨v,d⟩ := hg.total jw
      exact ⟨j,v,jw,d,((k j v d).1 x).mpr (.inr ⟨i,u,BM.succ_hit hj,a,hu⟩)⟩
    · rintro ⟨j,v,_,d,hx⟩
      rcases ((k j v d).1 x).mp hx with h | ⟨i,u,_,a,hu⟩
      · exact ⟨z,b,hz,hb,h⟩
      · exact ⟨i,u,hf.domain a,a,hu⟩
  apply null_of_budgets Z hw hm (BorelSet.seq ht hf (fun i a d => (h i a d).1))
  intro d _ _ o _ hp
  have code := hp.ratCode hm
  have hprob := hm
  obtain ⟨S,H,_,_,_,_,_,cont⟩ := hprob
  have m : MapTo g w S := ⟨hg.1,fun i a e => (H _).mpr (k i a e).2.1⟩
  obtain ⟨i,u,r,p⟩ := (cont g t o d m inc he code).mp hp
  exact null_avoid hm (k i u r).2 p

#print axioms null_sequence
end IU892Transfer
