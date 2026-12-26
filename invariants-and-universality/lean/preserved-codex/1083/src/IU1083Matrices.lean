import IU1083Graphs

/-! Ground choice at the least ordinal witness. Only the enumerating
relation for the range bound comes from the well-ordering axiom. -/
noncomputable section
namespace IU1083.FO.Streams
open IU1082 IUActualGroundForcing ZFSet Represented Numbers
variable {n : ℕ} {M : Z}

def eligible (Y H f i j t p : Z) :=
  p ∈ Y ∧ pair (pair i j) p ∈ H ∧ pair p t ∈ f

def pick (Y H f a i j p : Z) :=
  ∃ t ∈ a, eligible Y H f i j t p ∧ ∀ u ∈ t, ¬∃ q ∈ Y, eligible Y H f i j u q

theorem eligible_def (Y H f i j t p : Fin n) :
    Represented (fun _ e => eligible (e Y) (e H) (e f) (e i) (e j) (e t) (e p)) := by
  unfold eligible
  apply both
  · apply member
  apply both
  · apply OrdinalTests.double_pair
  · apply pairMem

theorem pick_def (Y H f a i j p : Fin n) :
    Represented (fun _ e => pick (e Y) (e H) (e f) (e a) (e i) (e j) (e p)) := by
  unfold pick
  apply existsIn
  apply both
  · apply eligible_def
  apply allIn
  apply no
  apply existsIn
  apply eligible_def

theorem unique {Y H f a i j x y : Z} (o : a.IsOrdinal) (c : Covers Y a f)
    (hx : pick Y H f a i j x) (hy : pick Y H f a i j y) : x = y := by
  obtain ⟨t,ht,h,k⟩ := hx
  obtain ⟨u,hu,r,s⟩ := hy
  rcases (o.mem ht).mem_trichotomous (o.mem hu) with p|rfl|p
  · exact (s _ p ⟨x,h.1,h⟩).elim
  · exact c.single _ h.1 _ r.1 _ ht h.2.2 r.2.2
  · exact (k _ p ⟨y,r.1,r⟩).elim

theorem matrix : ∀ᶠ M in finiteZFC, RandomRaw.MatrixChoice M := by
  have h := pick_def (n := 7) 3 4 5 6 2 1 0
  filter_upwards [basic,ground,matrix_of h] with M b g m H hh total
  have hY := child_mem hh g
  obtain ⟨a,ha,o,f,hf,c⟩ := b.choice _ hY
  have one (i j : ℕ) : ∃ p, pick (children H) H f a (nat i) (nat j) p := by
    obtain ⟨p,hp⟩ := total i j
    obtain ⟨t,ht,u⟩ := c.onto _ (right_bound hp)
    let W := {v : Z | v ∈ a ∧ ∃ q ∈ children H, eligible (children H) H f (nat i) (nat j) v q}
    have hW : W.Nonempty := ⟨t,ht,p,right_bound hp,right_bound hp,hp,u⟩
    obtain ⟨v,⟨hv,q,_,e⟩,k⟩ := mem_wf.has_min W hW
    exact ⟨q,v,hv,e,fun z hz l => k z ⟨o.mem_trans hz hv,l⟩ hz⟩
  choose s hs using one
  refine ⟨s,m _ ((((nilIn.push ha).push hf).push hh).push hY) s ?_,
    fun i j => (hs i j).choose_spec.2.1.2.1⟩
  intro i j
  have k := hs i j
  exact ⟨b.trans.mem_trans k.choose_spec.2.1.1 hY,fun v _ =>
    ⟨fun h => unique o c k h,fun h => h ▸ k⟩⟩

theorem restrict : ∀ᶠ M in finiteZFC, RandomRaw.Restrict M := by
  have h : Represented (fun M (e : Env 5) => ∃ i ∈ e 1, ∃ w ∈ M, pair i w ∈ e 2 ∧
      ∃ p ∈ e 3, pair i p ∈ e 4 ∧ e 0 = pair w p) := by
    apply existsIn
    apply Represented.some
    apply both
    · apply pairMem
    apply existsIn
    apply both
    · apply pairMem
    · apply pairEq
  filter_upwards [basic,ground,h.sep] with M b g s C hc F hf S hs
  have k := s _ ((((nilIn.push hs).push hc).push hf).push b.infinity)
    _ (g.prod (child_mem hf g) hc)
  refine ⟨_,k,fun z _ => ?_⟩
  rw [mem_sep]
  refine ⟨And.right,fun t => ⟨?_,t⟩⟩
  obtain ⟨i,_,w,_,h,p,hp,_,rfl⟩ := t
  exact pair_mem_prod.mpr ⟨right_bound h,hp⟩

def Candidate (M C O L D i k p : Z) :=
  p ∈ C ∧ pair i p ∈ D ∧ ∃ q ∈ C, pair q p ∈ O ∧
    ∃ z ∈ M, Pairing i k z ∧ pair (pair q i) z ∈ L

theorem candidate_def (C O L D i k p : Fin n) :
    Represented (fun M e => Candidate M (e C) (e O) (e L) (e D) (e i) (e k) (e p)) := by
  unfold Candidate
  apply both
  · apply member
  apply both
  · apply pairMem
  apply existsIn
  apply both
  · apply pairMem
  apply Represented.some
  apply both
  · apply pairing_def
  · apply OrdinalTests.double_pair

theorem candidate_iff (b : Basic M) (C O L D : Z) (i k : ℕ) (p : Z) :
    Candidate M C O L D (nat i) (nat k) p ↔ RandomRaw.candidate C O L D i k p := by
  simp only [Candidate,RandomRaw.candidate,Pairing,binary_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨_,_,rfl,h⟩ => h,fun h => ⟨_,natural b _,rfl,h⟩⟩

theorem pools : ∀ᶠ M in finiteZFC, ∀ C ∈ M, ∀ O ∈ M, ∀ L ∈ M, ∀ D ∈ M, ∀ e ∈ M,
    RandomRaw.pool C O L D e ∈ M := by
  have h : Represented (fun M (a : Env 8) => ∃ i ∈ a 2, ∃ k ∈ a 2, a 0 = pair i k ∧
      (Candidate M (a 3) (a 4) (a 5) (a 6) i k (a 1) ∨ (¬∃ q ∈ a 3,
        Candidate M (a 3) (a 4) (a 5) (a 6) i k q) ∧ a 1 = a 7)) := by
    apply existsIn
    apply existsIn
    apply both
    · apply pairEq
    apply either
    · apply candidate_def
    apply both
    · apply no
      apply existsIn
      apply candidate_def
    · apply equal
  filter_upwards [basic,ground,h.pairs] with M b g s C hc O ho L hl D hd e he
  have k := s _ ((((((nilIn.push he).push hd).push hl).push ho).push hc).push b.infinity)
    _ (g.prod b.infinity b.infinity) _ (insert_mem g he hc)
  convert k using 1
  apply ZFSet.ext
  intro z
  rw [RandomRaw.pool,mem_pairSep,mem_pairSep]
  simp only [Fin.cons_zero]
  refine exists_congr fun x => and_congr_right fun _ => exists_congr fun p =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have a (i k : ℕ) : RandomRaw.allowed C O L D e i k p ↔
      Candidate M C O L D (nat i) (nat k) p ∨
        (¬∃ q ∈ C, Candidate M C O L D (nat i) (nat k) q) ∧ p = e := by
    simp only [RandomRaw.allowed,candidate_iff b]
    exact or_congr_right <| and_congr_left fun _ => not_congr
      ⟨fun ⟨q,t⟩ => ⟨q,t.1,t⟩,fun ⟨q,_,t⟩ => ⟨q,t⟩⟩
  constructor
  · rintro ⟨i,j,t,u⟩
    exact ⟨_,nat_omega i,_,nat_omega j,t,(a i j).mp u⟩
  · rintro ⟨i,hi,j,hj,t,u⟩
    obtain ⟨r,rfl⟩ := omega_elim hi
    obtain ⟨v,rfl⟩ := omega_elim hj
    exact ⟨r,v,t,(a r v).mpr u⟩

end IU1083.FO.Streams
