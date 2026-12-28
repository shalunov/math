import IU1772SpineRule
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
open IUActualGroundForcing ZFSet Thin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem sequence_exists (W : Space N) (ht : Indexed N t) (rt : Regular N t) (ha : A ∈ N)
    (sub : A ⊆ t) (high : High t A) : ∃ F ∈ N, SequenceOn t A F := by
  have step (i) (it : i ∈ t) (f) (fm : f ∈ N) (h : Governed i t f (RuleAt t A)) :
      ∃ z ∈ t, RuleAt t A i f z := by
    obtain ⟨w,wt,b⟩ := bounded_func rt it fm h.1
    obtain ⟨y,l,u⟩ := high _ wt
    have c : Candidate t A i f y :=
      ⟨fun j k a _ m => rt.1.1.2.1 _ (sub l) _ u _ (b _ k _ m),.inr l⟩
    obtain ⟨x,⟨p,q⟩,_⟩ := rt.1.1.least (d := Candidate t A i f) ⟨_,sub l,c⟩
    exact ⟨x,p,q⟩
  obtain ⟨F,m,h⟩ := recursive W ht.1 rt.1.1 ht (rule_def W ht.1 ha) step
  refine ⟨F,m,h.1,?_⟩
  intro i k y _ p
  exact (agree_rule (F := part i t F) (g := F) fun j l w u =>
    part_pair.trans (and_iff_left ⟨l,u⟩)).mp (h.2 i k y p)

theorem sequence_unique (ot : OrdinalSet t) (h : SequenceOn t A F) (k : SequenceOn t A g) :
    F = g := by
  have one (i) : i ∈ t → ∀ x y, pair i x ∈ F → pair i y ∈ g → x = y := by
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro it x y p q
      have agree (j) (ji : j ∈ i) (_w) (_wt : _w ∈ t) : pair j _w ∈ F ↔ pair j _w ∈ g := by
        have jt := ot.1 _ it _ ji
        obtain ⟨u,r,_⟩ := k.1.2 _ jt
        obtain ⟨v,s,_⟩ := h.1.2 _ jt
        exact ⟨fun l => (ih _ ji jt _ _ l r).symm ▸ r, fun l => (ih _ ji jt _ _ s l) ▸ s⟩
      have xt := (pair_mem_prod.mp (h.1.1 p)).2
      have yt := (pair_mem_prod.mp (k.1.1 q)).2
      have v := (agree_rule agree).mp (h.2 _ it _ xt p)
      have u := k.2 _ it _ yt q
      rcases ot.2.2 _ xt _ yt with w|w|w
      · exact (u.2 _ w v.1).elim
      · exact w
      exact (v.2 _ w u.1).elim
  refine ZFSet.ext fun w => ⟨?_,?_⟩
  · intro p
    obtain ⟨i,l,x,_,rfl⟩ := mem_prod.mp (h.1.1 p)
    obtain ⟨y,q,_⟩ := k.1.2 _ l
    exact (one _ l _ _ p q).symm ▸ q
  intro q
  obtain ⟨i,l,x,_,rfl⟩ := mem_prod.mp (k.1.1 q)
  obtain ⟨y,p,_⟩ := h.1.2 _ l
  exact (one _ l _ _ p q) ▸ p

theorem rises (s : SequenceOn t A F) (h : pair i x ∈ F) (m : pair j y ∈ F)
    (l : i ∈ j) : x ∈ y := by
  obtain ⟨jt,yt⟩ := pair_mem_prod.mp (s.1.1 m)
  exact (s.2 _ jt _ yt m).1.1 _ l _ (pair_mem_prod.mp (s.1.1 h)).2 h

theorem continuous (ot : OrdinalSet t) (s : SequenceOn t A F) (lim : LimitIndex i)
    (p : pair i y ∈ F) : ∀ x, x ∈ y ↔ ∃ j ∈ i, ∃ w, pair j w ∈ F ∧ x ∈ w := by
  obtain ⟨it,yt⟩ := pair_mem_prod.mp (s.1.1 p)
  intro x
  constructor
  · intro xy
    have u := (s.2 _ it _ yt p).2 _ xy
    by_contra bad
    refine u ⟨?_,.inl lim⟩
    intro j ji w wt q
    rcases ot.2.2 _ wt _ (ot.1 _ yt _ xy) with k|k|k
    · exact k
    · obtain ⟨a,ai,ja⟩ := lim.2 _ ji
      obtain ⟨z,r,_⟩ := s.1.2 _ (ot.1 _ it _ ai)
      exact (bad ⟨a,ai,z,r,k ▸ rises s q r ja⟩).elim
    exact (bad ⟨_,ji,w,q,k⟩).elim
  rintro ⟨j,l,w,q,r⟩
  exact ot.2.1 _ yt _ (rises s q p l) _ r

end MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
end
