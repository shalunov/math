import IU11122Dyadic
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem old_omega : ι V.omega = (𝓔).omega := rfl

theorem check_app (mf : V.Map f a b) (hi : V.mem i a) :
    (𝓔).app (ι f) (ι i) = ι (V.app f i) := by
  apply (𝓔).laws.application _ _ _ ((old_edge P gen _ _ _).mpr (mf.2 i hi).2)
  intro z hz
  obtain ⟨w,hw,e⟩ := (old_members P gen f _).mp hz
  obtain ⟨k,_,rfl⟩ := mf.1 w hw
  have eq : (𝓔).ordered (ι k) (ι (V.app f k)) = (𝓔).ordered (ι i) z :=
    (old_ordered P gen _ _).symm.trans e
  obtain ⟨l,r⟩ := ordered_inj (M := 𝓔) eq
  have ki := check_injective P gen l
  exact ki ▸ r.symm

theorem check_map (mf : V.Map f a b) : (𝓔).Map (ι f) (ι a) (ι b) := by
  constructor
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := (old_members P gen f _).mp hw
    obtain ⟨k,hk,rfl⟩ := mf.1 v hv
    refine ⟨ι k,(old_iff P gen _ _).mpr hk,?_⟩
    rw [check_app P gen mf hk]
    exact old_ordered P gen _ _
  · intro w hw
    obtain ⟨k,hk,rfl⟩ := (old_members P gen a _).mp hw
    rw [check_app P gen mf hk]
    exact ⟨(old_iff P gen _ _).mpr (mf.2 k hk).1,(old_edge P gen _ _ _).mpr (mf.2 k hk).2⟩

theorem check_equiv (eq : V.Equinum a b) : (𝓔).Equinum (ι a) (ι b) := by
  obtain ⟨f,mf,inj,on⟩ := eq
  refine ⟨ι f,check_map P gen mf,?_,?_⟩
  · intro x y hx hy h
    obtain ⟨i,hi,rfl⟩ := (old_members P gen a _).mp hx
    obtain ⟨k,hk,rfl⟩ := (old_members P gen a _).mp hy
    rw [check_app P gen mf hi,check_app P gen mf hk] at h
    exact congrArg ι (inj _ _ hi hk (check_injective P gen h))
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := (old_members P gen b _).mp hz
    obtain ⟨i,hi,e⟩ := on _ hv
    exact ⟨ι i,(old_iff P gen _ _).mpr hi,(check_app P gen mf hi).trans (congrArg ι e)⟩

theorem check_product (pr : ProdSet V.toSets a b t) :
    ProdSet (𝓔).toSets (ι a) (ι b) (ι t) := by
  intro z
  constructor
  · intro hz
    obtain ⟨v,hv,rfl⟩ := (old_members P gen t _).mp hz
    obtain ⟨i,j,hi,hj,rfl⟩ := (pr _).mp hv
    exact ⟨ι i,ι j,(old_iff P gen _ _).mpr hi,(old_iff P gen _ _).mpr hj,old_ordered P gen _ _⟩
  · rintro ⟨i,j,hi,hj,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (old_members P gen a _).mp hi
    obtain ⟨y,hy,rfl⟩ := (old_members P gen b _).mp hj
    have eq : ι (V.ordered x y) = (𝓔).ordered (ι x) (ι y) := old_ordered P gen _ _
    rw [← eq]
    exact (old_iff P gen _ _).mpr ((pr _).mpr ⟨x,y,hx,hy,rfl⟩)

def carry (a : N V) : N 𝓔 := ⟨ι a.val,(old_iff P gen _ _).mpr a.num⟩

theorem carry_all (a : N 𝓔) : ∃ m : N V, carry P gen m = a := by
  obtain ⟨u,hu,e⟩ := (old_members P gen V.omega a.val).mp a.num
  exact ⟨⟨u,hu⟩,N.ext e⟩

theorem carry_lt : carry P gen A < carry P gen B ↔ A < B :=
  N.lt.trans ((old_iff P gen _ _).trans N.lt.symm)

theorem carry_pos (ha : 0 < A) : 0 < carry P gen A :=
  (carry_lt P gen (A := 0)).mpr ha

theorem carry_next (a : N V) : carry P gen (a+1) = carry P gen a + 1 := by
  apply N.ext
  change ι (a+1).val = _
  rw [next_val,next_val]
  exact old_succ P gen _

theorem carry_mul (a b : N V) : carry P gen (a*b) = carry P gen a * carry P gen b := by
  apply N.ext
  obtain ⟨_,p,pr,eq⟩ := (mul_iff (A := a) (B := b)).mpr rfl
  exact (mul_iff (A := carry P gen a) (B := carry P gen b)).mp
    ⟨(carry P gen (a*b)).num,ι p,check_product P gen pr,check_equiv P gen eq⟩

theorem carry_add (a b : N V) : carry P gen (a+b) = carry P gen a + carry P gen b := by
  apply N.ext
  obtain ⟨_,u,v,dis,un,eu,ev⟩ := (add_iff (A := a) (B := b)).mpr rfl
  refine (add_iff (A := carry P gen a) (B := carry P gen b)).mp
    ⟨(carry P gen (a+b)).num,ι u,ι v,?_,?_,check_equiv P gen eu,check_equiv P gen ev⟩
  · intro z hu hv
    obtain ⟨i,hi,rfl⟩ := (old_members P gen u _).mp hu
    exact dis i hi ((old_iff P gen _ _).mp hv)
  intro z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := (old_members P gen (a+b).val _).mp h
    exact ((un _).mp hi).imp (old_iff P gen _ _).mpr (old_iff P gen _ _).mpr
  · rintro (h|h)
    · obtain ⟨i,hi,rfl⟩ := (old_members P gen u _).mp h
      exact (old_iff P gen _ _).mpr ((un _).mpr (.inl hi))
    obtain ⟨i,hi,rfl⟩ := (old_members P gen v _).mp h
    exact (old_iff P gen _ _).mpr ((un _).mpr (.inr hi))

theorem carry_frac (a b : N V) :
    ι (frac a b) = frac (carry P gen a) (carry P gen b) := old_ordered P gen _ _

theorem carry_rat_lt (hb : 0 < B) (hn : 0 < M) :
    RatLT (𝓔).toSets (ι (frac A B)) (ι (frac K M)) ↔ RatLT V.toSets (frac A B) (frac K M) := by
  rw [carry_frac,carry_frac,frac_lt (carry_pos P gen hb) (carry_pos P gen hn),
    frac_lt hb hn,← carry_mul,← carry_mul,carry_lt]

theorem carry_positive (hp : PosRat V.toSets q) : PosRat (𝓔).toSets (ι q) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos hp
  rw [carry_frac]
  exact positive (carry_pos P gen ha) (carry_pos P gen hb)

theorem positive_from_ground {w : (𝓔).obj} (h : PosRat (𝓔).toSets w) :
    ∃ q, PosRat V.toSets q ∧ ι q = w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := read_pos h
  obtain ⟨k,rfl⟩ := carry_all P gen a
  obtain ⟨l,rfl⟩ := carry_all P gen b
  exact ⟨_,positive ((carry_lt P gen (A := 0)).mp ha) ((carry_lt P gen (A := 0)).mp hb),
    carry_frac P gen k l⟩

end
end IU11122
