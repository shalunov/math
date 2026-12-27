import CrossFactor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {Z : Set M.obj} {p b x y : M.obj}

variable (z : Generic (tripleOrder A) Z)

def secondFilter (z : Generic (tripleOrder A) Z) : Set (Ext (factor_first z)).obj :=
  { x | ∃ p a, M.ordered p a ∈ Z ∧ (emb (factor_first z)).j a = x }

theorem second_of_step (h : M.ordered q b ∈ Z)
    (u : IU11121.Forcing.Refines (tripleOrder A) (M.ordered q b) (M.ordered p a)) :
    IU11121.Forcing.Refines (successor A (factor_first z))
      ((emb (factor_first z)).j b) ((emb (factor_first z)).j a) := by
  have v := (triple_simple.mp u.1).2.1
  have w := (triple_simple.mp u.2.1).2.1
  exact ⟨((emb (factor_first z)).mem _ _).mpr v,((emb (factor_first z)).mem _ _).mpr w,
    (compare_at A (factor_first z) v w).mpr ⟨_,projects z h,((step_simple _ _ _ _ _).mp u.2.2).2⟩⟩

include z in
theorem restrict_joint (m : M.ordered p a ∈ Z) (u : q ∈ firstFilter M Z) :
    ∃ r b, M.ordered r b ∈ Z ∧ IU11121.Forcing.Refines (first M) r q ∧
      IU11121.Forcing.Refines (tripleOrder A) (M.ordered r b) (M.ordered p a) := by
  obtain ⟨t,⟨v,ht⟩,d⟩ := u
  obtain ⟨x,hx,h,k⟩ := z.directed _ m _ ht
  obtain ⟨r,b,_,_,_,rfl⟩ := z.valid _ hx
  exact ⟨_,_,hx,(first_of_step k).trans d,h⟩

theorem factor_upper (m : M.ordered p a ∈ Z) (hv : M.mem b A.Q)
    (j : (successor A (factor_first z)).below ((emb (factor_first z)).j a)
      ((emb (factor_first z)).j b)) {u : M.obj} (hu : u ∈ firstFilter M Z) (cov : Covers M u b) :
    ∃ r, M.ordered r b ∈ Z ∧ IU11121.Forcing.Refines (first M) r u := by
  let g := factor_first z
  obtain ⟨q,hq,k⟩ := (compare_at _ g (triple_simple.mp (z.valid _ m)).2.1 hv).mp j
  obtain ⟨t,ht,tu,tq⟩ := g.directed _ hu _ hq
  obtain ⟨r,c,f,l,d⟩ := restrict_joint z m ht
  have ru := l.trans tu
  have rq := l.trans tq
  have ok := lower_hand (triple_simple.mpr ⟨g.valid _ hu,hv,cov⟩) ru
  have test : (tripleOrder A).below (M.ordered r a) (M.ordered r b) :=
    (step_simple _ _ _ _ _).mpr ⟨fun _ h => h,lower_edge rq.2.2 k⟩
  have w := lower_hand d.2.1 (first_of_step d)
  have step : (tripleOrder A).below (M.ordered r c) (M.ordered r a) :=
    (step_simple _ _ _ _ _).mpr ⟨fun _ h => h,((step_simple _ _ _ _ _).mp d.2.2).2⟩
  exact ⟨r,z.weaker _ f _ ⟨d.1,ok,(tripleOrder A).trans d.1 w ok step test⟩,ru⟩

theorem factor_eq : joint A (factor_first z) (secondFilter z) = Z := by
  ext x
  constructor
  · rintro ⟨h,p,b,rfl,hp,q,a,m,t⟩
    obtain rfl := (emb (factor_first z)).inj _ _ t
    obtain ⟨r,hr,l⟩ := factor_upper z m (triple_simple.mp h).2.1
      ((successor A (factor_first z)).refl _ (((emb (factor_first z)).mem _ _).mpr
        (triple_simple.mp h).2.1)) hp (triple_simple.mp h).2.2
    exact z.weaker _ hr _ (lower_first h l)
  · intro m
    have h := z.valid _ m
    obtain ⟨p,a,_,_,_,rfl⟩ := h
    exact ⟨z.valid _ m,p,a,rfl,projects z m,p,a,m,rfl⟩

end IU13B2.Dyadic.Cross
