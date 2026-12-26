import SINStrictCard16410

/-! Cartesian rearrangements and distributivity for the exact internal
set codes which occur when the signed cross-products are expanded. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private def Quad (M : ZFCModel.{0}) (x a b c d : M.obj) : Prop :=
  ∃ l r, l = M.ordered a b ∧ r = M.ordered c d ∧ x = M.ordered l r

private theorem dQuad (M : ZFCModel.{0}) (x a b c d : Nat) :
    M.D (fun s => Quad M (s x) (s a) (s b) (s c) (s d)) := by unfold Quad; sets16410

private theorem quad_iff (x a b c d : M.obj) :
    Quad M x a b c d ↔ x = M.ordered (M.ordered a b) (M.ordered c d) :=
  ⟨fun ⟨_,_,h,k,e⟩ => e.trans (by rw [h,k]),fun e => ⟨_,_,rfl,rfl,e⟩⟩

private theorem quad_product {A B C D AB CD P : M.obj}
    (a : M.Product A B AB) (b : M.Product C D CD) (p : M.Product AB CD P) (x : M.obj) :
    M.mem x P ↔ ∃ i j k l, M.mem i A ∧ M.mem j B ∧ M.mem k C ∧ M.mem l D ∧ Quad M x i j k l := by
  constructor
  · intro hx
    obtain ⟨u,v,hu,hv,rfl⟩ := (p x).mp hx
    obtain ⟨i,j,hi,hj,rfl⟩ := (a u).mp hu
    obtain ⟨k,l,hk,hl,rfl⟩ := (b v).mp hv
    exact ⟨i,j,k,l,hi,hj,hk,hl,_,_,rfl,rfl,rfl⟩
  · rintro ⟨i,j,k,l,hi,hj,hk,hl,_,_,rfl,rfl,rfl⟩
    exact (p _).mpr ⟨_,_,(a _).mpr ⟨i,j,hi,hj,rfl⟩,(b _).mpr ⟨k,l,hk,hl,rfl⟩,rfl⟩

/-- (A×B)×(C×D) ≈ (A×C)×(B×D), with all six given sets unchanged. -/
theorem quad_interleave {A B C D AB CD AC BD P Q : M.obj}
    (ab : M.Product A B AB) (cd : M.Product C D CD) (ac : M.Product A C AC) (bd : M.Product B D BD)
    (p : M.Product AB CD P) (q : M.Product AC BD Q) : M.Equinum P Q := by
  have side (A B C D AB CD AC BD P Q : M.obj)
      (ab : M.Product A B AB) (cd : M.Product C D CD) (ac : M.Product A C AC) (bd : M.Product B D BD)
      (p : M.Product AB CD P) (q : M.Product AC BD Q) : M.AtMost P Q := by
    let test x y := ∃ a b c d, Quad M x a b c d ∧ Quad M y a c b d
    obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
      (fun s => ∃ a b c d, Quad M (s 0) a b c d ∧ Quad M (s 1) a c b d)
      (ZFCModel.D.some (ZFCModel.D.some (ZFCModel.D.some (ZFCModel.D.some ((dQuad M 4 3 2 1 0).both (dQuad M 5 3 1 2 0))))))
    change M.Rel P Q r test at hr
    refine disjoint_codes hr (fun x hx => ?_) ?_
    · obtain ⟨a,b,c,d,ha,hb,hc,hd,x⟩ := (quad_product ab cd p x).mp hx
      have y : Quad M (M.ordered (M.ordered a c) (M.ordered b d)) a c b d :=
        (quad_iff _ _ _ _ _).mpr rfl
      exact ⟨_,(quad_product ac bd q _).mpr ⟨a,c,b,d,ha,hc,hb,hd,y⟩,a,b,c,d,x,y⟩
    · rintro x y z _ _ _ ⟨a,b,c,d,h,e⟩ ⟨a',b',c',d',h',e'⟩
      have eq := ((quad_iff _ _ _ _ _).mp e).symm.trans ((quad_iff _ _ _ _ _).mp e')
      obtain ⟨ac,bd⟩ := ordered_inj eq
      obtain ⟨rfl,rfl⟩ := ordered_inj ac
      obtain ⟨rfl,rfl⟩ := ordered_inj bd
      exact ((quad_iff _ _ _ _ _).mp h).trans ((quad_iff _ _ _ _ _).mp h').symm
  exact antisymm (side A B C D AB CD AC BD P Q ab cd ac bd p q)
    (side A C B D AC BD AB CD Q P ac bd ab cd q p)

/-- (A×B)×(C×D) ≈ (A×D)×(B×C), the other diagonal permutation. -/
theorem quad_cross {A B C D AB CD AD BC P Q : M.obj}
    (ab : M.Product A B AB) (cd : M.Product C D CD) (ad : M.Product A D AD) (bc : M.Product B C BC)
    (p : M.Product AB CD P) (q : M.Product AD BC Q) : M.Equinum P Q := by
  let test x y := ∃ a b c d, Quad M x a b c d ∧ Quad M y a d b c
  obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
    (fun s => ∃ a b c d, Quad M (s 0) a b c d ∧ Quad M (s 1) a d b c)
    (ZFCModel.D.some (ZFCModel.D.some (ZFCModel.D.some (ZFCModel.D.some ((dQuad M 4 3 2 1 0).both (dQuad M 5 3 0 2 1))))))
  obtain ⟨s,hs⟩ := M.relate Q P (M.env A)
    (fun s => ∃ a b c d, Quad M (s 1) a b c d ∧ Quad M (s 0) a d b c)
    (ZFCModel.D.some (ZFCModel.D.some (ZFCModel.D.some (ZFCModel.D.some ((dQuad M 5 3 2 1 0).both (dQuad M 4 3 0 2 1))))))
  change M.Rel P Q r test at hr
  change M.Rel Q P s (fun y x => test x y) at hs
  refine antisymm (disjoint_codes hr (fun x hx => ?_) ?_) (disjoint_codes hs (fun y hy => ?_) ?_)
  · obtain ⟨a,b,c,d,ha,hb,hc,hd,x⟩ := (quad_product ab cd p x).mp hx
    have y : Quad M (M.ordered (M.ordered a d) (M.ordered b c)) a d b c :=
      (quad_iff _ _ _ _ _).mpr rfl
    exact ⟨_,(quad_product ad bc q _).mpr ⟨a,d,b,c,ha,hd,hb,hc,y⟩,a,b,c,d,x,y⟩
  · rintro x y z _ _ _ ⟨a,b,c,d,h,e⟩ ⟨a',b',c',d',h',e'⟩
    have eq := ((quad_iff _ _ _ _ _).mp e).symm.trans ((quad_iff _ _ _ _ _).mp e')
    obtain ⟨ac,bd⟩ := ordered_inj eq
    obtain ⟨rfl,rfl⟩ := ordered_inj ac
    obtain ⟨rfl,rfl⟩ := ordered_inj bd
    exact ((quad_iff _ _ _ _ _).mp h).trans ((quad_iff _ _ _ _ _).mp h').symm
  · obtain ⟨a,d,b,c,ha,hd,hb,hc,y⟩ := (quad_product ad bc q y).mp hy
    have x : Quad M (M.ordered (M.ordered a b) (M.ordered c d)) a b c d :=
      (quad_iff _ _ _ _ _).mpr rfl
    exact ⟨_,(quad_product ab cd p _).mpr ⟨a,b,c,d,ha,hb,hc,hd,x⟩,a,b,c,d,x,y⟩
  · rintro x y z _ _ _ ⟨a,b,c,d,h,e⟩ ⟨a',b',c',d',h',e'⟩
    have eq := ((quad_iff _ _ _ _ _).mp h).symm.trans ((quad_iff _ _ _ _ _).mp h')
    obtain ⟨ab,cd⟩ := ordered_inj eq
    obtain ⟨rfl,rfl⟩ := ordered_inj ab
    obtain ⟨rfl,rfl⟩ := ordered_inj cd
    exact ((quad_iff _ _ _ _ _).mp e).trans ((quad_iff _ _ _ _ _).mp e').symm

/-- Right distribution of the actual tagged union over the original
Cartesian product, with no external type or cardinal arithmetic. -/
theorem tagged_product_distribution {A B C T AC BC P Q : M.obj}
    (t : Tagged M A B T) (ac : M.Product A C AC) (bc : M.Product B C BC)
    (p : M.Product T C P) (q : Tagged M AC BC Q) : M.Equinum P Q := by
  let test x y := ∃ t a b u v, u = M.ordered t a ∧ v = M.ordered a b ∧
    x = M.ordered u b ∧ y = M.ordered t v
  obtain ⟨r,hr⟩ := M.relate P Q (M.env A)
    (fun s => ∃ t a b u v, u = M.ordered t a ∧ v = M.ordered a b ∧
      s 0 = M.ordered u b ∧ s 1 = M.ordered t v) (by sets16410)
  obtain ⟨s,hs⟩ := M.relate Q P (M.env A)
    (fun s => ∃ t a b u v, u = M.ordered t a ∧ v = M.ordered a b ∧
      s 1 = M.ordered u b ∧ s 0 = M.ordered t v) (by sets16410)
  change M.Rel P Q r test at hr
  change M.Rel Q P s (fun y x => test x y) at hs
  refine antisymm (disjoint_codes hr (fun x hx => ?_) ?_) (disjoint_codes hs (fun y hy => ?_) ?_)
  · obtain ⟨u,c,hU,hc,rfl⟩ := (p x).mp hx
    rcases (t _).mp hU with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩
    · exact ⟨_,(q _).mpr (.inl ⟨_,(ac _).mpr ⟨a,c,ha,hc,rfl⟩,rfl⟩),_,a,c,_,_,rfl,rfl,rfl,rfl⟩
    · exact ⟨_,(q _).mpr (.inr ⟨_,(bc _).mpr ⟨b,c,hb,hc,rfl⟩,rfl⟩),_,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ y _ _ _ ⟨t,a,b,_,_,rfl,rfl,rfl,e⟩ ⟨t',a',b',_,_,rfl,rfl,rfl,f⟩
    obtain ⟨rfl,v⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj v
    rfl
  · rcases (q y).mp hy with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨a,c,ha,hc,rfl⟩ := (ac _).mp hv
      exact ⟨_,(p _).mpr ⟨_,c,(t _).mpr (.inl ⟨a,ha,rfl⟩),hc,rfl⟩,_,a,c,_,_,rfl,rfl,rfl,rfl⟩
    · obtain ⟨b,c,hb,hc,rfl⟩ := (bc _).mp hv
      exact ⟨_,(p _).mpr ⟨_,c,(t _).mpr (.inr ⟨b,hb,rfl⟩),hc,rfl⟩,_,b,c,_,_,rfl,rfl,rfl,rfl⟩
  · rintro _ _ x _ _ _ ⟨t,a,b,_,_,rfl,rfl,e,rfl⟩ ⟨t',a',b',_,_,rfl,rfl,f,rfl⟩
    obtain ⟨u,rfl⟩ := ordered_inj (e.symm.trans f)
    obtain ⟨rfl,rfl⟩ := ordered_inj u
    rfl

end IU16410.SINMetric

#print axioms IU16410.SINMetric.quad_interleave
#print axioms IU16410.SINMetric.quad_cross
#print axioms IU16410.SINMetric.tagged_product_distribution
