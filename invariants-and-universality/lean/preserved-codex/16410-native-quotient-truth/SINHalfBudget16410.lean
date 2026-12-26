import SINRestrictAlloc16410

/-! If a finite allocation has total mass strictly below a dyadic
threshold, two disjoint parts cannot both reach the next (half)
threshold. The argument uses disjoint internal cardinal injections and
the genuine model-coded doubling equation, not external real sums. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def BelowScale (M : ZFCModel.{0}) (num den scale : M.obj) : Prop :=
  ∃ P, M.Product num scale P ∧ StrictCard M P den

private theorem dCartesian (M : ZFCModel.{0}) (a b p : Nat) :
    M.D (fun s => M.Product (s a) (s b) (s p)) := by unfold Sets.Product; sets16410

theorem dBelowScale (M : ZFCModel.{0}) (num den scale : Nat) :
    M.D (fun s => BelowScale M (s num) (s den) (s scale)) := by
  unfold BelowScale StrictCard
  exact D.some ((dCartesian M (num+1) (scale+1) 0).both
    ((D.atMost M 0 (den+1)).both (D.atMost M (den+1) 0).neg))

private theorem equi_rev {A B : M.obj} (h : M.Equinum A B) : M.Equinum B A :=
  antisymm (sym_bound h) (small_of_equinum h)

theorem cost_lt_below_scale {num den scale : M.obj} :
    CostLT M num den M.one scale ↔ BelowScale M num den scale := by
  constructor
  · rintro ⟨P,Q,hP,hQ,l,k⟩
    have e := singleton_product_cardinal hQ
    exact ⟨P,hP,ZFCModel.trans l (small_of_equinum e),
      fun bad => k (ZFCModel.trans (small_of_equinum e) bad)⟩
  · rintro ⟨P,hP,l,k⟩
    obtain ⟨Q,hQ⟩ := M.cartesian M.one den
    have e := singleton_product_cardinal hQ
    exact ⟨P,Q,hP,hQ,ZFCModel.trans l (sym_bound e),fun bad => k (ZFCModel.trans (sym_bound e) bad)⟩

theorem below_scale_compare {a b c P : M.obj} (p : M.Product a c P) :
    BelowScale M a b c ↔ StrictCard M P b := by
  constructor
  · rintro ⟨Q,q,h⟩
    have e : Q = P := M.laws.ext _ _ fun x => (q x).trans (p x).symm
    exact e ▸ h
  · exact fun h => ⟨P,p,h⟩

private theorem tag_two {D P : M.obj} (p : M.Product M.two D P) : Tagged M D D P := by
  intro z
  constructor
  · intro h
    obtain ⟨b,x,hb,hx,rfl⟩ := (p z).mp h
    rcases (M.mem_succ _ _).mp hb with h|rfl
    · rcases (M.mem_succ M.empty b).mp h with h|rfl
      · exact (M.laws.empty_spec b h).elim
      · exact .inl ⟨x,hx,rfl⟩
    · exact .inr ⟨x,hx,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact (p _).mpr ⟨M.empty,x,(M.mem_succ _ _).mpr
        (.inl ((M.mem_succ _ _).mpr (.inr rfl))),hx,rfl⟩
    · exact (p _).mpr ⟨M.one,x,(M.mem_succ _ _).mpr (.inr rfl),hx,rfl⟩

private theorem product_strict_left {A B C P Q : M.obj} (p : M.Product C A P) (q : M.Product C B Q)
    (fB : FiniteSet M B) (fC : FiniteSet M C) (inh : ∃ x, M.mem x C)
    (lt : StrictCard M A B) : StrictCard M P Q := by
  obtain ⟨D,y,dB,yB,yD,inj⟩ := strict_card_has_omission lt
  obtain ⟨R,hR⟩ := M.cartesian C D
  obtain ⟨z,hz⟩ := inh
  have sub : M.sub R Q := by
    intro x hx
    obtain ⟨u,v,hu,hv,rfl⟩ := (hR _).mp hx
    exact (q _).mpr ⟨u,v,hu,dB v hv,rfl⟩
  have mQ := (q (M.ordered z y)).mpr ⟨z,y,hz,yB,rfl⟩
  have mR : ¬M.mem (M.ordered z y) R := by
    intro h
    obtain ⟨u,v,_,hv,eq⟩ := (hR _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    exact yD hv
  exact strict_card_from_omission (finite_product q fC fB) sub mQ mR
    (product_atMost p hR (M.refl_bound C) inj)

private theorem product_interchange_left {A B C BC AC P Q : M.obj}
    (bc : M.Product B C BC) (ac : M.Product A C AC) (p : M.Product A BC P) (q : M.Product B AC Q) :
    M.Equinum P Q := by
  let test x y := ∃ a b c u v, u = M.ordered b c ∧ v = M.ordered a c ∧
    x = M.ordered a u ∧ y = M.ordered b v
  have side (A B C BC AC P Q : M.obj)
      (bc : M.Product B C BC) (ac : M.Product A C AC) (p : M.Product A BC P) (q : M.Product B AC Q) :
      M.AtMost P Q := by
    obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
      (fun s => ∃ a b c u v, u = M.ordered b c ∧ v = M.ordered a c ∧
        s 0 = M.ordered a u ∧ s 1 = M.ordered b v) (by sets16410)
    change M.Rel P Q r test at hr
    refine disjoint_codes hr (fun x hx => ?_) ?_
    · obtain ⟨a,u,ha,hu,rfl⟩ := (p x).mp hx
      obtain ⟨b,c,hb,hc,rfl⟩ := (bc u).mp hu
      exact ⟨_,(q _).mpr ⟨b,_,hb,(ac _).mpr ⟨a,c,ha,hc,rfl⟩,rfl⟩,a,b,c,_,_,rfl,rfl,rfl,rfl⟩
    · rintro _ _ y _ _ _ ⟨a,b,c,_,_,rfl,rfl,rfl,eq⟩ ⟨a',b',c',_,_,rfl,rfl,rfl,eq'⟩
      obtain ⟨rfl,e⟩ := ordered_inj (eq.symm.trans eq')
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      rfl
  exact antisymm (side A B C BC AC P Q bc ac p q) (side B A C AC BC Q P ac bc q p)

private theorem tagged_disjoint_embed {L R Q S : M.obj} (tag : Tagged M L R S)
    (l : M.sub L Q) (r : M.sub R Q) (disj : ∀ x, M.mem x L → ¬M.mem x R) : M.AtMost S Q := by
  obtain ⟨p,hp⟩ := M.relate S Q (push M.empty (M.env M.one))
    (fun s => s 0 = M.ordered (s 2) (s 1) ∨ s 0 = M.ordered (s 3) (s 1)) (by sets16410)
  change M.Rel S Q p (fun s x => s = M.ordered M.empty x ∨ s = M.ordered M.one x) at hp
  have left (x) (h : M.mem (M.ordered M.empty x) S) : M.mem x L := by
    rcases (tag _).mp h with ⟨y,hy,e⟩|⟨y,hy,e⟩
    · exact (ordered_inj e).2.symm ▸ hy
    · exact (M.succ_ne _ (ordered_inj e).1.symm).elim
  have right (x) (h : M.mem (M.ordered M.one x) S) : M.mem x R := by
    rcases (tag _).mp h with ⟨y,hy,e⟩|⟨y,hy,e⟩
    · exact (M.succ_ne _ (ordered_inj e).1).elim
    · exact (ordered_inj e).2.symm ▸ hy
  refine disjoint_codes hp (fun z hz => ?_) ?_
  · rcases (tag z).mp hz with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨x,l x hx,.inl rfl⟩
    · exact ⟨x,r x hx,.inr rfl⟩
  · rintro x y z hx hy _ (rfl|rfl) (rfl|rfl)
    · rfl
    · exact (disj z (left z hx) (right z hy)).elim
    · exact (disj z (left z hy) (right z hx)).elim
    · rfl

/-- Literal impossible pair of large disjoint allocations: each lower
bound is at the next dyadic denominator; the upper bound is at its
predecessor. -/
theorem disjoint_halves_impossible {L R N den d d' X Y : M.obj}
    (fN : FiniteSet M N) (fden : FiniteSet M den) (hd' : M.mem d' M.omega) (dd : TimesTwo M M.two d d')
    (l : M.sub L N) (r : M.sub R N) (disj : ∀ x, M.mem x L → ¬M.mem x R)
    (hx : M.Product L d' X) (hy : M.Product R d' Y)
    (total : BelowScale M N den d) (ll : M.AtMost den X) (rr : M.AtMost den Y) : False := by
  obtain ⟨P,hP,strict⟩ := total
  have dNat : M.mem M.two M.omega :=
    M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  have twoF : FiniteSet M M.two := ⟨_,dNat,antisymm (M.refl_bound _) (M.refl_bound _)⟩
  have inh : ∃ x, M.mem x M.two :=
    ⟨M.one,(M.mem_succ _ _).mpr (.inr rfl)⟩
  obtain ⟨DD,hDD,eDD⟩ := dd
  obtain ⟨P',hP'⟩ := M.cartesian M.two P
  obtain ⟨D',hD'⟩ := M.cartesian M.two den
  have strict' := product_strict_left hP' hD' fden twoF inh strict
  obtain ⟨S,_,hS⟩ := finite_tagged_sum (finite_sub l fN) (finite_sub r fN)
  have sN := tagged_disjoint_embed hS l r disj
  obtain ⟨T,hT⟩ := M.cartesian S d'
  obtain ⟨T',hT'⟩ := M.cartesian N d'
  obtain ⟨T'',hT''⟩ := M.cartesian N DD
  have fromT := product_atMost hT hT' sN (M.refl_bound d')
  have fd' : FiniteSet M d' := ⟨d',hd',antisymm (M.refl_bound _) (M.refl_bound _)⟩
  obtain ⟨U,_,hU⟩ := finite_tagged_sum (finite_product hx (finite_sub l fN) fd')
    (finite_product hy (finite_sub r fN) fd')
  have inject := tagged_atMost (tag_two hD') hU ll rr
  have unpack := sym_bound (tagged_product_distribution hS hx hy hT hU)
  have move := product_equinum hT' hT'' (antisymm (M.refl_bound _) (M.refl_bound _)) (equi_rev eDD)
  have exchange := product_interchange_left hDD hP hT'' hP'
  exact strict'.2 (ZFCModel.trans inject (ZFCModel.trans unpack (ZFCModel.trans fromT
    (ZFCModel.trans (small_of_equinum move) (small_of_equinum exchange)))))

end IU16410.SINMetric

#print axioms IU16410.SINMetric.dBelowScale
#print axioms IU16410.SINMetric.cost_lt_below_scale
#print axioms IU16410.SINMetric.disjoint_halves_impossible
