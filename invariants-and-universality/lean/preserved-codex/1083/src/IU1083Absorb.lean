import IU1083Offsets

/-! The internal partial enumeration used in cardinal preservation.
No ambient enumeration of an infinite ground ordinal enters this argument. -/
noncomputable section
namespace IU1083.FO.Offsets
open IU1082 IUActualGroundForcing ZFSet Represented Numbers
variable {M a b z : Z} {n : ℕ}

def Label (M a b k z : Z) :=
  ∃ d ∈ M, ∃ e ∈ M, d = nat 0 ∧ e = nat 1 ∧ ∃ t ∈ M, ∃ u ∈ M,
    Pairing d k t ∧ Offset a t u ∧ ((u ∈ b ∧ z = u) ∨ (u ∉ b ∧ Pairing e k z))

theorem label_iff (B : Basic M) (ha : a ∈ M) (k : ℕ) :
    Label M a b (nat k) z ↔ z = index a b k := by
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,_,_,_,_,h,⟨i,rfl,rfl⟩,t⟩
    rw [Pairing,binary_iff] at h
    obtain rfl := nat_injective h
    unfold index
    rcases t with ⟨t,v⟩|⟨t,v⟩
    · rwa [ite_eq_left t]
    · rw [ite_eq_right t]
      exact (binary_iff _ _ _ _).mp v
  · intro h
    refine ⟨_,natural B _,_,natural B _,rfl,rfl,_,natural B (Nat.pair 0 k),
      _,climb_mem B ha (Nat.pair 0 k),(binary_iff _ _ _ _).mpr rfl,⟨_,rfl,rfl⟩,?_⟩
    unfold index at h
    split at h
    next k => exact .inl ⟨k,h⟩
    next k => exact .inr ⟨k,(binary_iff _ _ _ _).mpr h⟩

theorem label_def (a b k z : Fin n) :
    Represented (fun M e => Label M (e a) (e b) (e k) (e z)) := by
  unfold Label
  apply Represented.some
  apply Represented.some
  apply both
  · apply zero_def
  apply both
  · exact Text.code_def true 0
  apply Represented.some
  apply Represented.some
  apply both
  · apply pairing_def
  apply both
  · apply offset_def
  apply either
  · apply both
    · apply member
    · apply equal
  · apply both
    · apply no
      apply member
    · apply pairing_def

def Rel (M b g t z : Z) :=
  ∃ x ∈ b, ∃ y ∈ M, t = pair x y ∧ ∃ a ∈ b, root a ∧ ∃ n ∈ M, Offset a n x ∧
    ∃ i ∈ M, pair y i ∈ g ∧ ∃ k ∈ M, Pairing n i k ∧ Label M a b k z

theorem rel_def :
    Represented (fun M (e : Env 4) => Rel M (e 2) (e 3) (e 0) (e 1)) := by
  unfold Rel root
  apply existsIn
  apply Represented.some
  apply both
  · apply pairEq
  apply existsIn
  apply both
  · apply no
    apply existsIn
    apply succ_def
  apply Represented.some
  apply both
  · apply offset_def
  apply Represented.some
  apply both
  · apply pairMem
  apply Represented.some
  apply both
  · apply pairing_def
  · apply label_def

theorem absorb : ∀ᶠ (M : Z) in finiteZFC, ∀ b ∈ M, b.IsOrdinal → Infinite (↥b) →
    ∀ S ∈ M, Counted M S → ∃ J ∈ M, Covers (prod b S) b J := by
  filter_upwards [basic,ground,rel_def.pairs] with M B G s b hb o u S hs h
  obtain ⟨g,hg,p⟩ := h
  let J := pairSep (Rel M b g) (prod b S) b
  have hj : J ∈ M := s _ ((nilIn.push hg).push hb) _ (G.prod hb hs) _ hb
  have decode (t z : Z) (e : pair t z ∈ J) :
      ∃ a ∈ b, root a ∧ ∃ (n i : ℕ) (y : Z), t = pair (climb a n) y ∧
        pair y (nat i) ∈ g ∧ z = index a b (Nat.pair n i) := by
    obtain ⟨_,_,_,_,eq,x,_,y,_,et,a,ha,r,n,_,⟨m,rfl,rfl⟩,_,_,v,k,_,⟨l,i,w,rfl,rfl⟩,f⟩ :=
      mem_pairSep.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain rfl := nat_injective w
    exact ⟨a,ha,r,m,i,y,et,v,(label_iff B (B.trans.mem_trans ha hb) _).mp f⟩
  refine ⟨J,hj,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp ht
    obtain ⟨a,n,r,rfl⟩ := decompose x
    have ha := below o hx
    obtain ⟨i,hi⟩ := p.onto _ hy
    have hz : index a b (Nat.pair n i) ∈ b := by
      unfold index
      split
      · assumption
      · exact finite_in o u _
    exact ⟨_,hz,mem_pairSep.mpr ⟨_,ht,_,hz,rfl,_,hx,y,B.trans.mem_trans hy hs,
      rfl,a,ha,r,_,natural B n,⟨n,rfl,rfl⟩,_,natural B i,hi,_,natural B (Nat.pair n i),
      (binary_iff _ _ _ _).mpr rfl,(label_iff B (B.trans.mem_trans ha hb) _).mpr rfl⟩⟩
  · intro t _ t' _ z _ he he'
    obtain ⟨a,ha,r,n,i,y,rfl,v,q⟩ := decode t z he
    obtain ⟨a',ha',r',n',i',y',rfl,v',q'⟩ := decode t' z he'
    obtain ⟨rfl,w⟩ := index_unique o ha ha' r r' (q.symm.trans q')
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp w
    rw [p.single v v']

theorem size_arithmetic : ∀ᶠ M in finiteZFC, Size.Arithmetic M := by
  filter_upwards [Ranks.ranks,diag_mem,absorb,OrdinalTests.decide_mem,OrdinalTests.compress,
    Text.words_mem,Text.order_mem] with M r d a k c w o
  exact ⟨r,d,a,k _ w _ o,c w o⟩

theorem first : ∀ᶠ M in finiteZFC, ∃ a, FirstUncountable M a := by
  have h : Represented (fun _ (e : Env 5) => ¬ ∃ x ∈ e 1, ∃ y ∈ e 2,
      pair y (e 0) ∈ e 3 ∧ pair x y ∈ e 4 ∧ e 0 ∈ x) := by
    apply no
    apply existsIn
    apply existsIn
    apply both
    · apply pairMem
    apply both
    · apply pairMem
    · apply member
  filter_upwards [basic,h.sep] with M B s
  obtain ⟨P,hp,p⟩ := B.power _ B.infinity
  obtain ⟨a,ha,o,f,hf,t⟩ := B.choice _ hp
  have large : ¬ Counted M a := by
    rintro ⟨g,hg,c⟩
    let d := ZFSet.omega.sep (fun i => ¬ ∃ x ∈ P, ∃ y ∈ a, pair y i ∈ g ∧ pair x y ∈ f ∧ i ∈ x)
    have hd : d ∈ M := s _ ((((nilIn.push hf).push hg).push ha).push hp) _ B.infinity
    have hdP := (p _ hd).mpr (fun _ hi => (mem_sep.mp hi).1)
    obtain ⟨y,hy,ey⟩ := t.onto d hdP
    obtain ⟨i,hi⟩ := c.onto y hy
    have hn : nat i ∉ d := fun e => (mem_sep.mp e).2 ⟨d,hdP,y,hy,hi,ey,e⟩
    apply hn
    refine mem_sep.mpr ⟨nat_omega _,?_⟩
    rintro ⟨x,hx,u,hu,k,r,w⟩
    obtain rfl := c.single hi k
    exact hn (t.single _ hx _ hdP _ hy r ey ▸ w)
  obtain ⟨b,⟨hb,hbo,l⟩,v⟩ := mem_wf.has_min {b : Z | b ∈ M ∧ b.IsOrdinal ∧ ¬Counted M b}
    ⟨a,ha,o,large⟩
  exact ⟨b,hb,hbo,l,fun x hx => by_contra fun k =>
    v x ⟨B.trans.mem_trans hx hb,hbo.mem hx,k⟩ hx⟩

end IU1083.FO.Offsets
