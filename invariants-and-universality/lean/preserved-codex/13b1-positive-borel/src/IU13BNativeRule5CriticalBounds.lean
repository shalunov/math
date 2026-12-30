import IU13BEmbPairs
import IU13B1RegularSmall

/-! Restricted critical point argument for the original Rule 5.
The graph test and inverse-map construction adapt IU13BEmbCover,
IU13BWCritical and IU13BWInaccessible at
e6547f07c0a1db313632dc46dc61242e8cc46272.
Only ordinal domains and their power sets are used. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.RankClock.Critical
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
universe u
variable {M : ZFCModel.{u}} {X N j F b w κ A f : M.obj}

def IsPair (M : ZFCModel.{u}) (Z u v p : M.obj) :=
  ∀ t, M.mem t Z → (M.mem t p ↔ t = u ∨ t = v)

theorem isPair_iff (tx : M.isTrans X) {u v p : M.obj}
    (hu : M.mem u X) (hv : M.mem v X) (hp : M.mem p X) :
    IsPair M X u v p ↔ p = M.pair u v := by
  constructor
  · intro e
    apply M.laws.ext
    intro t
    rw [M.laws.pair_spec]
    constructor
    · exact fun h => (e _ (tx _ hp _ h)).mp h
    · rintro (rfl|rfl)
      · exact (e _ hu).mpr (.inl rfl)
      · exact (e _ hv).mpr (.inr rfl)
  · rintro rfl t _
    exact M.laws.pair_spec _ _ _

def Link (M : ZFCModel.{u}) (Z F b w : M.obj) :=
  ∃ p, M.mem p Z ∧ ∃ u, M.mem u Z ∧ ∃ v, M.mem v Z ∧
    M.mem p F ∧ IsPair M Z b b u ∧ IsPair M Z b w v ∧ IsPair M Z u v p

theorem link_iff (tx : M.isTrans X) (hf : M.mem F X)
    (hb : M.mem b X) (hw : M.mem w X) : Link M X F b w ↔ M.atPair F b w := by
  constructor
  · rintro ⟨p,hp,u,hu,v,hv,t,l,r,e⟩
    rw [(isPair_iff tx hu hv hp).mp e,(isPair_iff tx hb hb hu).mp l,
      (isPair_iff tx hb hw hv).mp r] at t
    exact t
  · intro t
    have p := tx _ hf _ t
    refine ⟨_,p,M.pair b b,tx _ p _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
      M.pair b w,tx _ p _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),t,?_,?_,?_⟩ <;>
      exact fun _ _ => M.laws.pair_spec _ _ _

theorem dLink (M : ZFCModel.{u}) :
    Adm M (fun Z v => Link M Z (v 2) (v 4) (v 5)) := by
  have l := ((member M 9 7).iff ((equal M 9 4).or (equal M 9 4))).all 9
  have r := ((member M 9 8).iff ((equal M 9 4).or (equal M 9 5))).all 9
  have e := ((member M 9 6).iff ((equal M 9 7).or (equal M 9 8))).all 9
  exact ((((member M 6 2).and (l.and (r.and e))).some 8).some 7).some 6

def High (M : ZFCModel.{u}) (X κ A f : M.obj) :=
  ∀ x, M.mem x X → M.mem x κ → ∃ i, M.mem i X ∧ M.mem i A ∧
    ∀ z, M.mem z X → Link M X f i z → ¬M.mem z x

theorem high_formula (M : ZFCModel.{u}) :
    Emb.Adm M (fun X v => High M X (v 0) (v 1) (v 2)) := by
  have p := ((dLink M).imp (Emb.member M 5 3).neg).all 5
  exact ((Emb.member M 3 0).imp (((Emb.member M 4 1).and p).some 4)).all 3


/-- A domain whose image consists of fixed ground elements supports
no cofinal map into the critical point. The universal graph test
does not presuppose that all edges of the image graph are old. -/
theorem bound (e : Elementary M X N j) (tx : M.isTrans X) (n : M.isTrans N)
    (mk : M.mem κ X) (ma : M.mem A X) (m : M.Map f A κ) (t : M.mem f X)
    (fix : ∀ i, M.mem i κ → M.app j i = i) (move : M.mem κ (M.app j κ))
    (back : ∀ i, M.mem i (M.app j A) → M.mem i A ∧ M.app j i = i) :
    ∃ b, M.mem b κ ∧ ∀ i, M.mem i A → M.mem (M.app f i) b := by
  apply Classical.byContradiction
  intro bad
  have p : High M X κ A f := by
    intro x _ hx
    apply Classical.byContradiction
    intro no
    refine bad ⟨x,hx,?_⟩
    intro i hi
    have mi := tx _ ma _ hi
    apply Classical.byContradiction
    intro nz
    apply no
    refine ⟨i,mi,hi,fun z mz b => ?_⟩
    rwa [← map_at m ((link_iff tx t mi mz).mp b)]
  have q : High M N (M.app j κ) (M.app j A) (M.app j f) :=
    (e.transfer3 (high_formula M) mk ma t).mp p
  obtain ⟨i,mi,ij,r⟩ := q _ (n _ (e.1.2 _ mk).1 _ move) move
  obtain ⟨ia,fi⟩ := back i ij
  obtain ⟨z,l⟩ := m.2 _ ia
  have h := e.atPair tx n t l
  rw [fi,fix _ z] at h
  have y := n _ (n _ (e.1.2 _ mk).1 _ move) _ z
  exact r _ y ((link_iff n (e.1.2 _ t).1 mi y).mpr h) z


/-- Every member of the image of the power set of a fixed ordinal
below κ is an actual subset of that ordinal, hence fixed. -/
theorem power_back (e : Elementary M X N j) (tx : M.isTrans X) (n : M.isTrans N)
    (mk : M.mem κ X) (tk : M.isTrans κ)
    (fix : ∀ i, M.mem i κ → M.app j i = i)
    (bk : M.mem b κ) (px : M.mem (M.power b) X) :
    ∀ i, M.mem i (M.app j (M.power b)) → M.mem i (M.power b) ∧ M.app j i = i := by
  have bx := tx _ mk _ bk
  have test := e.transfer3 (((Emb.member M 3 0).imp
    (((Emb.member M 4 3).imp (Emb.member M 4 1)).all 4)).all 3) px bx bx
  have sub : ∀ i, M.mem i N → M.mem i (M.app j (M.power b)) →
      ∀ z, M.mem z N → M.mem z i → M.mem z (M.app j b) :=
    test.mp (fun _ _ ip _ _ zi => (M.laws.power_spec _ _).mp ip _ zi)
  rw [fix _ bk] at sub
  intro i ij
  have iy := n _ (e.1.2 _ px).1 _ ij
  have ib : M.sub i b := fun z zi => sub i iy ij z (n _ iy _ zi) zi
  have ip := (M.laws.power_spec _ _).mpr ib
  exact ⟨ip,e.fix_sub tx n (tx _ px _ ip) bx ib (fix _ bk) (fun _ zb => fix _ (tk _ bk _ zb))⟩

theorem small_of_bounds (c : M.InfiniteCard κ)
    (bounded : ∀ f, M.Map f A κ →
      ∃ b, M.mem b κ ∧ ∀ i, M.mem i A → M.mem (M.app f i) b) :
    Small M κ A := by
  have no : ¬M.AtMost κ A := by
    rintro ⟨g,m,i⟩
    obtain ⟨R,r⟩ := M.relate A κ (M.env g)
      (fun t => ∀ z, M.atPair (t 2) z (t 0) → z = t 1) (by int16410)
    change M.Rel A κ R (fun x y => ∀ z, M.atPair g z x → z = y) at r
    obtain ⟨F,q,u⟩ := select r (fun x _ => by
      rcases Classical.em (∃ z, M.atPair g z x) with ⟨z,p⟩|h
      · refine ⟨z,(pair_domain m p).1,fun w t => i _ _ (pair_domain m t).1
          (pair_domain m p).1 ((map_at m t).trans (map_at m p).symm)⟩
      · have z : M.mem M.empty κ := c.2.elim (fun e => e.symm ▸ M.laws.infinity.1.1)
          (fun e => c.1.1.1 _ e _ M.laws.infinity.1.1)
        exact ⟨_,z,fun _ t => (h ⟨_,t⟩).elim⟩)
    obtain ⟨b,hb,t⟩ := bounded F q
    have z := m.2 _ hb
    have x := t _ z.1
    rw [← u _ z.1 _ z.2] at x
    exact not_self M _ x
  obtain ⟨b,_,hb,p⟩ := below_cardinal c.1 no
  exact ⟨b,hb,p⟩

end IU13B1.RankClock.Critical
