import IU11122SignedMaps

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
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

theorem check_tag_one : ι V.one = (𝓔).one := old_succ P gen V.empty

theorem check_plus (a b : N V) :
    ι (plusQ a b) = plusQ (carry P gen a) (carry P gen b) := by
  have h : ι (plusQ a b) = (𝓔).ordered (𝓔).empty (ι (frac a b)) := old_ordered P gen _ _
  rw [h,carry_frac]
  rfl

theorem check_minus (a b : N V) :
    ι (minusQ a b) = minusQ (carry P gen a) (carry P gen b) := by
  have h : ι (minusQ a b) = (𝓔).ordered (ι V.one) (ι (frac a b)) := old_ordered P gen _ _
  rw [h,check_tag_one,carry_frac]
  rfl

theorem check_high (a b : N V) :
    ι (highQ a b) = highQ (carry P gen a) (carry P gen b) := by
  unfold highQ denomQ
  rw [carry_frac,carry_add,carry_add,carry_add,carry_add]

theorem check_low (a b : N V) :
    ι (lowQ a b) = lowQ (carry P gen a) (carry P gen b) := by
  unfold lowQ denomQ
  rw [carry_frac,carry_add,carry_add]

theorem rise_check (h : Rise V s q) : Rise 𝓔 (ι s) (ι q) := by
  obtain ⟨a,b,hb,⟨rfl,rfl⟩|⟨ha,rfl,rfl⟩⟩ := h
  · rw [check_plus,check_high]
    exact rise_plus _ (carry_pos P gen hb)
  rw [check_minus,check_low]
  exact rise_minus (carry_pos P gen ha) (carry_pos P gen hb)

theorem rise_from_ground {s q : (𝓔).obj} (h : Rise 𝓔 s q) :
    ∃ t u, Rise V t u ∧ ι t = s ∧ ι u = q := by
  obtain ⟨a,b,hb,side⟩ := h
  obtain ⟨c,rfl⟩ := carry_all P gen a
  obtain ⟨d,rfl⟩ := carry_all P gen b
  have hd := (carry_lt P gen (A := 0)).mp hb
  rcases side with ⟨rfl,rfl⟩|⟨ha,rfl,rfl⟩
  · exact ⟨_,_,rise_plus c hd,check_plus P gen c d,check_high P gen c d⟩
  exact ⟨_,_,rise_minus ((carry_lt P gen (A := 0)).mp ha) hd,
    check_minus P gen c d,check_low P gen c d⟩

theorem check_comparison (pq : PosRat V.toSets q) (pr : PosRat V.toSets r) :
    RatLT (𝓔).toSets (ι q) (ι r) ↔ RatLT V.toSets q r := by
  obtain ⟨a,b,_,hb,rfl⟩ := read_pos pq
  obtain ⟨c,d,_,hd,rfl⟩ := read_pos pr
  exact carry_rat_lt P gen hb hd

theorem check_same (pu : PosRat V.toSets u) (pq : PosRat V.toSets q) :
    SameRatio 𝓔 (ι u) (ι q) ↔ SameRatio V u q := by
  constructor
  · intro h
    refine ⟨pq,fun r pr => ?_⟩
    have k := h.2 _ (carry_positive P gen pr)
    rw [check_comparison P gen pu pr,check_comparison P gen pq pr,
      check_comparison P gen pr pu,check_comparison P gen pr pq] at k
    exact k
  intro h
  refine ⟨carry_positive P gen pq,fun t pt => ?_⟩
  obtain ⟨r,pr,rfl⟩ := positive_from_ground P gen pt
  rw [check_comparison P gen pu pr,check_comparison P gen pq pr,
    check_comparison P gen pr pu,check_comparison P gen pr pq]
  exact h.2 r pr

theorem bridge_check (h : Bridge V s q) : Bridge 𝓔 (ι s) (ι q) := by
  obtain ⟨u,l,k⟩ := h
  exact ⟨_,rise_check P gen l,(check_same P gen l.valid.2.1 k.1).mpr k⟩

theorem bridge_from_ground {s q : (𝓔).obj} (h : Bridge 𝓔 s q) :
    ∃ t r, Bridge V t r ∧ ι t = s ∧ ι r = q := by
  obtain ⟨u,l,k⟩ := h
  obtain ⟨t,w,rise,rfl,rfl⟩ := rise_from_ground P gen l
  obtain ⟨r,pr,rfl⟩ := positive_from_ground P gen k.1
  exact ⟨t,r,⟨w,rise,(check_same P gen rise.valid.2.1 pr).mp k⟩,rfl,rfl⟩

theorem bridge_iff_check :
    Bridge 𝓔 (ι s) (ι q) ↔ Bridge V s q := by
  refine ⟨fun h => ?_,bridge_check P gen⟩
  obtain ⟨t,r,b,et,er⟩ := bridge_from_ground P gen h
  rwa [← check_injective P gen et,← check_injective P gen er]

/-- Even if the ambient extension has new objects, both components
of any edge in the checked relation are old. -/
theorem edge_from_ground {s q : (𝓔).obj} (m : (𝓔).atPair (ι b) s q) :
    ∃ t r, ι t = s ∧ ι r = q := by
  obtain ⟨w,_,e⟩ := (old_members P gen b _).mp m
  have z : (𝓔).mem ((𝓔).pair s q) (ι w) := by
    rw [e]
    exact ((𝓔).laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨u,_,k⟩ := (old_members P gen w _).mp z
  have l : (𝓔).mem s (ι u) := by
    rw [k]
    exact ((𝓔).laws.pair_spec _ _ _).mpr (.inl rfl)
  have h : (𝓔).mem q (ι u) := by
    rw [k]
    exact ((𝓔).laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨t,_,ht⟩ := (old_members P gen u _).mp l
  obtain ⟨r,_,hr⟩ := (old_members P gen u _).mp h
  exact ⟨t,r,ht,hr⟩

theorem check_thresholds (h : Thresholds V b) : Thresholds 𝓔 (ι b) := by
  intro s q
  constructor
  · intro m
    obtain ⟨t,r,rfl,rfl⟩ := edge_from_ground P gen m
    exact bridge_check P gen ((h t r).mp ((old_edge P gen _ _ _).mp m))
  intro m
  obtain ⟨t,r,k,rfl,rfl⟩ := bridge_from_ground P gen m
  exact (old_edge P gen _ _ _).mpr ((h _ _).mpr k)

end
end IU11122
