import IU11122ChartDecoder

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem checked_subset (h : V.sub a b) : (𝓔).sub (ι a) (ι b) := by
  intro x mx
  obtain ⟨i,m,rfl⟩ := (old_members P gen _ _).mp mx
  exact (old_iff P gen _ _).mpr (h _ m)

theorem checked_path (hf : PathRun V b f) : PathRun 𝓔 (ι b) (ι f) := by
  have cm := check_map P gen hf.1
  refine ⟨cm,?_,?_⟩
  · have e := (old_edge P gen _ _ _).mpr hf.2.1
    rw [check_tag_one P gen] at e
    exact e
  intro t mt'
  obtain ⟨i,mi,rfl⟩ := (old_members P gen V.omega _).mp mt'
  let n : N V := ⟨i,mi⟩
  let a := numerator4 hf n
  have nxt : (𝓔).succ (ι i) = ι (n+1).val := by rw [next_val]; exact (old_succ P gen i).symm
  have e : (𝓔).atPair (ι f) (ι i) (carry P gen a).val :=
    (old_edge P gen _ _ _).mpr (hf.1.2 i mi).2
  have l : (𝓔).atPair (ι f) (ι (n+1).val) (carry P gen (numerator4 hf (n+1))).val :=
    (old_edge P gen _ _ _).mpr (hf.1.2 _ (n+1).num).2
  refine ⟨_,_,_,nxt.symm,e,l,?_⟩
  have eq : carry P gen (quad a) = quad (carry P gen a) := by
    unfold quad; rw [carry_add,carry_add]
  rcases num_step hf n with ⟨m,h⟩|⟨m,h⟩
  · change numerator4 hf (n+1) = quad a+1+1 at h
    rw [h,carry_next,carry_next,eq]
    exact four_on _ (carry P gen n) _ ((old_iff P gen _ _).mpr m)
  change numerator4 hf (n+1) = quad a at h
  rw [h,eq]
  exact four_off _ (carry P gen n) _ (mt (old_iff P gen _ _).mp m)

theorem checked_scale (hd : Dyadic V d) (i : N V) :
    scale4 (carry_dyadic P gen hd) (carry P gen i) = carry P gen (scale4 hd i) := by
  unfold scale4
  rw [← carry_next,carry_mul]
  have e : (carry_dyadic P gen hd).width (carry P gen (i+1)) =
      carry P gen (hd.width (i+1)) := N.ext (check_app P gen hd.map (i+1).num)
  rw [e]

theorem checked_limit4 (hd : Dyadic V d) (hf : PathRun V b f) (lim : Limit4 V V.omega d f y) :
    Limit4 𝓔 (𝓔).omega (ι d) (ι f) (ι y) := by
  have hh := carry_dyadic P gen hd
  have hc := checked_path P gen hf
  have cmp (q) (hq : PosRat V.toSets q) (i : N V) :
      RatLT (𝓔).toSets (ι q) (bandRat hh hc false (carry P gen i)) ↔
        RatLT V.toSets q (bandRat hd hf false i) := by
    have en : numerator4 hc (carry P gen i) = carry P gen (numerator4 hf i) :=
      N.ext (check_app P gen hf.1 i.num)
    have et : bandRat hh hc false (carry P gen i) = ι (bandRat hd hf false i) := by
      unfold bandRat; rw [en,checked_scale,carry_frac]; rfl
    obtain ⟨a,v,_,pv,rfl⟩ := read_pos hq
    rw [et]
    exact carry_rat_lt P gen (A := a) (K := numerator4 hf i) pv (scale_positive hd i)
  intro t
  constructor
  · intro m
    obtain ⟨q,mq,rfl⟩ := (old_members P gen _ _).mp m
    obtain ⟨pq,i,h⟩ := (limit4_spec hd hf lim).mp mq
    exact ⟨carry_positive P gen pq,_,(carry P gen i).num,
      (beyond_iff hh hc false (carry P gen i)).mpr ((cmp _ pq i).mpr h)⟩
  rintro ⟨pt,n,mn,k⟩
  obtain ⟨q,pq,rfl⟩ := positive_from_ground P gen pt
  obtain ⟨i,mi,rfl⟩ := (old_members P gen V.omega _).mp mn
  let a : N V := ⟨i,mi⟩
  exact (old_iff P gen q y).mpr ((limit4_spec hd hf lim).mpr
    ⟨pq,a,(cmp q pq a).mp ((beyond_iff hh hc false (carry P gen a)).mp k)⟩)

theorem checked_psi (ps : Psi V y x) : Psi 𝓔 (ι y) (ι x) := by
  intro t
  constructor
  · intro m
    obtain ⟨s,ms,rfl⟩ := (old_members P gen _ _).mp m
    obtain ⟨q,mq,h⟩ := (ps s).mp ms
    exact ⟨ι q,(old_iff P gen q y).mpr mq,bridge_check P gen h⟩
  rintro ⟨q,m,h⟩
  obtain ⟨s,r,br,rfl,rfl⟩ := bridge_from_ground P gen h
  exact (old_iff P gen s x).mpr ((ps _).mpr ⟨r,(old_iff P gen _ _).mp m,br⟩)

theorem checked_chart {T K : (𝓔).obj} (ch : SignedChart V d S E)
    (ext : SignedChart 𝓔 (ι d) T K) (sb : V.sub b V.omega) :
    (𝓔).app K (ι b) = ι (V.app E b) := by
  obtain ⟨f,y,hf,lim,_,ps⟩ := signed_chart_spec ch sb
  obtain ⟨_,_,_,_,_,ca,_⟩ := ch
  exact signed_chart_eq ext (checked_subset P gen sb) (checked_path P gen hf)
    (checked_limit4 P gen ca.1 hf lim) (checked_psi P gen ps)

theorem checked_decode {T K H' : (𝓔).obj} (ch : SignedChart V d S E)
    (ext : SignedChart 𝓔 (ι d) T K) (inv : InvertChart 𝓔 T K H') (sb : V.sub b V.omega) :
    (𝓔).app H' (ι (V.app E b)) = ι b := by
  rw [← checked_chart P gen ch ext sb]
  exact inv.2.1 _ (checked_subset P gen sb)

end
end IU11122
