import SignedGraevCuts16410

/-! A literal signed assignment and an internal evaluation graph on the
reduced words, obtained by applying the assignment along the finite
word and scanning in the target. No separation assumption on images. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option maxRecDepth 12000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A α h w y : M.obj} {G : GroupCode M}

theorem two_signs {t : M.obj} (ht : M.mem t M.two) : t = M.empty ∨ t = M.one := by
  rcases (M.mem_succ _ _).mp ht with h|h
  · exact .inl (((M.mem_succ _ _).mp h).resolve_left (M.laws.empty_spec t))
  exact .inr h

theorem signed_assignment (T : SignedGroupChart M A) (H : M.Map α A G.carrier) :
    ∃ h, M.Map h T.letters G.carrier ∧
      (∀ i, M.mem i A → M.app h (M.ordered i M.empty) = M.app α i) ∧
      ∀ a, M.mem a T.letters →
        G.prod (M.app h a) (M.app h (M.app T.opposite a)) = G.id := by
  obtain ⟨r,R⟩ := M.relate T.letters G.carrier (push α (push G.inv (push M.empty (M.env M.one))))
    (fun s => ∃ i v, M.atPair (s 2) i v ∧ ((s 0 = M.ordered i (s 4) ∧ s 1 = v) ∨
      (s 0 = M.ordered i (s 5) ∧ M.atPair (s 3) v (s 1)))) (by sets16410)
  change M.Rel T.letters G.carrier r (fun x y => ∃ i v, M.atPair α i v ∧
    ((x = M.ordered i M.empty ∧ y = v) ∨ (x = M.ordered i M.one ∧ M.atPair G.inv v y))) at R
  obtain ⟨m,_⟩ := Rel.map R (fun x hx => by
    obtain ⟨i,t,hi,ht,rfl⟩ := (T.signed.letters _).mp hx
    have a := H.2 _ hi
    rcases two_signs ht with rfl|rfl
    · refine ⟨_,a.1,⟨_,_,a.2,.inl ⟨rfl,rfl⟩⟩,?_⟩
      rintro y _ ⟨j,v,b,⟨eq,rfl⟩|⟨eq,_⟩⟩
      · rw [(ordered_inj eq).1,map_at H b]
      exact (M.succ_ne M.empty (ordered_inj eq).2.symm).elim
    · have z := G.unary.2 _ a.1
      refine ⟨_,z.1,⟨_,_,a.2,.inr ⟨rfl,z.2⟩⟩,?_⟩
      rintro y _ ⟨j,v,b,⟨eq,_⟩|⟨eq,inv⟩⟩
      · exact (M.succ_ne M.empty (ordered_inj eq).2).elim
      rw [(ordered_inj eq).1,map_at H b,map_at G.unary inv])
  have pos (i) (hi : M.mem i A) : M.app r (M.ordered i M.empty) = M.app α i := by
    have z : M.mem M.empty M.two := (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
    exact map_at m ((R.2 _ _ ((T.signed.letters _).mpr ⟨_,_,hi,z,rfl⟩)
      (H.2 _ hi).1).mpr ⟨_,_,(H.2 _ hi).2,.inl ⟨rfl,rfl⟩⟩)
  have neg (i) (hi : M.mem i A) : M.app r (M.ordered i M.one) = M.app G.inv (M.app α i) := by
    have o : M.mem M.one M.two := (M.mem_succ _ _).mpr (.inr rfl)
    have z := G.unary.2 _ (H.2 _ hi).1
    exact map_at m ((R.2 _ _ ((T.signed.letters _).mpr ⟨_,_,hi,o,rfl⟩)
      z.1).mpr ⟨_,_,(H.2 _ hi).2,.inr ⟨rfl,z.2⟩⟩)
  refine ⟨r,m,pos,?_⟩
  intro x hx
  obtain ⟨i,t,hi,ht,rfl⟩ := (T.signed.letters _).mp hx
  rcases two_signs ht with rfl|rfl
  · rw [T.signed.negZero _ hi,pos i hi,neg i hi]
    exact (G.inv_law _ (H.2 _ hi).1).2
  rw [T.signed.negOne _ hi,pos i hi,neg i hi]
  exact (G.inv_law _ (H.2 _ hi).1).1

def RawEvaluation (M : ZFCModel.{0}) (S U mul id z ω h w y : M.obj) : Prop :=
  ∃ n l k, w = M.ordered n l ∧ M.mem n ω ∧ M.Map l n S ∧ M.Map k n U ∧
    (∀ i a b, M.atPair l i a → M.atPair h a b → M.atPair k i b) ∧
    RawWordValue M U mul id z k n y

theorem dRawEvaluation (M : ZFCModel.{0}) (S U mul id z ω h w y : Nat) :
    M.D (fun s => RawEvaluation M (s S) (s U) (s mul) (s id) (s z) (s ω) (s h) (s w) (s y)) := by
  unfold RawEvaluation
  iterate 3 apply D.some
  refine (D.orderedEq M (w+3) 2 1).both ((D.atom M 2 (ω+3)).both
    ((D.graph M 1 2 (S+3)).both ((D.graph M 0 2 (U+3)).both (D.both ?_ ?_))))
  · sets16410
  exact dRawWordValue M (U+3) (mul+3) (id+3) (z+3) 0 2 (y+3)

structure WordEvaluator (T : SignedGroupChart M A) (G : GroupCode M) (h E : M.obj) : Prop where
  letters : M.Map h T.letters G.carrier
  graph : M.Map E T.group.carrier G.carrier
  read : ∀ n l, M.mem (M.ordered n l) T.group.carrier →
    ∃ k, M.Map k n G.carrier ∧ (∀ i, M.mem i n → M.app k i = M.app h (M.app l i)) ∧
      RawWordValue M G.carrier G.mul G.id M.empty k n (M.app E (M.ordered n l))

theorem word_evaluator (T : SignedGroupChart M A) (H : M.Map h T.letters G.carrier) :
    ∃ E, WordEvaluator T G h E := by
  obtain ⟨r,R⟩ := M.relate T.group.carrier G.carrier
    (push T.letters (push G.carrier (push G.mul (push G.id (push M.empty (push M.omega (M.env h)))))))
    (fun s => RawEvaluation M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dRawEvaluation M 5 6 7 8 9 10 11 0 1)
  change M.Rel T.group.carrier G.carrier r
    (RawEvaluation M T.letters G.carrier G.mul G.id M.empty M.omega h) at R
  obtain ⟨E,F,eval⟩ := select R (fun x hx => by
    obtain ⟨n,l,rfl,hn,L,_⟩ := (T.word_iff _).mp hx
    obtain ⟨p,P⟩ := M.relate n G.carrier (push l (M.env h))
      (fun s => ∃ a, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) a (s 1)) (by sets16410)
    change M.Rel n G.carrier p (fun i v => ∃ a, M.atPair l i a ∧ M.atPair h a v) at P
    obtain ⟨k,K,m⟩ := select P (fun i hi => by
      have a := L.2 _ hi
      have b := H.2 _ a.1
      exact ⟨_,b.1,_,a.2,b.2⟩)
    obtain ⟨v,⟨p,V,hit⟩,_⟩ := word_value_unique G hn K
    refine ⟨v,(pair_domain V.map hit).2,n,l,k,rfl,hn,L,K,?_,
      (raw_word_value G hn K).mpr ⟨p,V,hit⟩⟩
    intro i a b ia ab
    have hi := (pair_domain L ia).1
    obtain ⟨u,iu,ub⟩ := m i hi
    have eq := (map_at L iu).symm.trans (map_at L ia)
    subst u
    exact ((map_at H ub).symm.trans (map_at H ab)) ▸ (K.2 i hi).2)
  refine ⟨E,H,F,?_⟩
  intro n l hl
  obtain ⟨j,u,k,t,_,L,K,evalk,v⟩ := eval _ hl
  obtain ⟨rfl,rfl⟩ := ordered_inj t
  exact ⟨k,K,fun i hi => map_at K (evalk _ _ _ (L.2 _ hi).2 (H.2 _ (L.2 _ hi).1).2),v⟩
end IU16410.DouchaMixed
