import IU632Witness
import IU632HighRead
import IU632Projection
import IU632Paint
import IU632Chan

/-! Sums, with the family of ordinal-only maps indexed by actual assignments
of the unordered tags to distinct input positions. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {κ θ : M.obj} {n : N M}

theorem Respects.widen {A t u : M.obj} (r : Respects n κ A t u)
    (hA : full M.mem A (quot M)) : Respects n κ (quot M) t u :=
  ⟨inj_mono r.1 (tag_sub hA.1 (fun _ h => h)),r.2⟩

theorem infinite_zero (h : InfiniteInitial M κ) : M.mem M.empty κ := by
  rcases h.2.1 with rfl|u
  · exact M.infinity.1.1
  · exact h.1.1 _ u _ M.infinity.1.1

theorem to_roster (ad : AD M) (hk : InfiniteInitial M κ) (ht : IsTheta M θ)
    (hle : θ = κ ∨ M.mem θ κ) {W : M.obj} (hw : Witness M n (sumSet M κ) W) :
    ∃ f g, Roster n κ f g ∧ Covers n κ f g := by
  have hz := infinite_zero hk
  obtain ⟨R,hR,stable⟩ := high_read ad hk.1 hz n W
  obtain ⟨L,hL,small⟩ := pure_image hw
  obtain ⟨D,hD⟩ := sep (M:=M) κ (p:=fun z => ¬ M.mem z L) (by fo)
  have fullD := complement_full hk ht hle (fun x hx => ((hL x).mp hx).1) small hD

  obtain ⟨d,hd,onto⟩ := postcompose hz fullD
  obtain ⟨f,g,maps,low,high⟩ := projection hk.1 hz (n:=n) (R:=R) (W:=W) stable hd
  refine ⟨f,g,maps,?_⟩
  intro B hB α hα
  obtain ⟨β,hβ,p⟩ := onto _ hα
  obtain ⟨hb,out⟩ := (hD _).mp hβ
  have z := (mem_tagged M (quot M) κ (rightTag M β)).mpr (.inr ⟨β,hb,rfl⟩)
  obtain ⟨u,hu,e⟩ := hw.2 _ (full_tagged hR hB) _ z
  obtain ⟨t,Y,pat,tag,b,r⟩ := pattern_exists hB.1 hu
  have rv := r.widen hR
  have ne : Y ≠ M.empty := by
    rintro rfl
    have pure := realize_tags rv tag (B:=M.empty) (fun _ h => h)
    exact out ((hL _).mpr ⟨hb,u,pure,e⟩)
  have eq : read M d (project M κ (read M W u)) = α := by
    rw [read_spec hw.1 e,project_right hb,read_spec hd p]
  by_cases holes : ThreeHoles n κ t
  · have yl : Low n κ Y := ⟨ne,t,pat,tag,holes⟩
    obtain ⟨x,c⟩ := mixed_encode pat tag rv
    exact .inl ⟨x.v,Y,(M.power_spec _ _).mpr x.sub,yl,b,eq ▸ low x Y u yl c⟩
  · have th : High n κ t := ⟨pat,holes⟩
    exact .inr ⟨t,Y,th,tag,b,eq ▸ high t u th r⟩

theorem empty_pattern (hn : S (S 1) ≤ n) (κ : M.obj) :
    ∃ t, Pattern n κ t ∧ Tags n κ t M.empty ∧ ThreeHoles n κ t := by
  have hκ : M.mem κ (M.succ κ) := (mem_succ _ _ _).mpr (.inr rfl)
  obtain ⟨t,ht,e⟩ := graph_exists_on n.v (B:=fun α => M.mem α (M.succ κ))
    (V.const κ) (fun _ _ => hκ)
  have k i hi := read_spec ht (e i hi)
  refine ⟨t,⟨ht,fun i _ hi _ ne => (ne (k i hi)).elim⟩,?_,?_⟩
  · intro α
    constructor
    · exact fun h => (M.empty_spec _ h).elim
    · rintro ⟨a,i,hi,rfl⟩
      exact (a (k i hi)).elim
  have h (a : N M) (ha : a < n) : Hole n κ t a.v := ⟨ha,k _ ha⟩
  have g : S (1 : N M) < n := Sle.mp hn
  have r : (1 : N M) < n := trans (next _) g
  have l : (0 : N M) < n := trans (next _) r
  refine ⟨_,_,_,h _ l,h _ r,h _ g,?_,?_,?_⟩
  · exact fun a => nz (N.ext a.symm)
  · exact fun a => sn _ (N.ext a.symm)
  · exact fun a => ne_of_lt (next (1 : N M)) (N.ext a)

theorem of_roster (ad : AD M) (hk : InfiniteInitial M κ) (ht : IsTheta M θ)
    (hle : θ = κ ∨ M.mem θ κ) (hn : S (S 1) ≤ n)
    {f g : M.obj} (maps : Roster n κ f g) (covers : Covers n κ f g) :
    ∃ W, Witness M n (sumSet M κ) W := by
  obtain ⟨_,j,hj,allJ⟩ := fixedJ M ad
  obtain ⟨W,hW,high,real⟩ := paint hk.1 maps hj
  refine ⟨W,hW,?_⟩
  intro S hS z hz
  obtain ⟨A,B,hA,hB,rfl⟩ := full_parts ad hk ht hle hS
  have supply (q r) (hq : M.mem q (quot M)) (hr : M.mem r (cantor M)) :
      ∃ T, triple M.mem A T ∧ app M.mem j T (M.ordered q r) :=
    allJ A hA _ ⟨_,_,hq,hr,(op_iff M _ _ _).mpr rfl⟩
  let x : Real M := ⟨M.empty,fun _ h => (M.empty_spec _ h).elim⟩
  rcases (mem_tagged _ _ _ _).mp hz with ⟨q,hq,rfl⟩|⟨α,hα,rfl⟩
  · obtain ⟨t,p,k,holes⟩ := empty_pattern hn κ
    obtain ⟨T,hT,e⟩ := supply q x.v hq ((M.power_spec _ _).mpr x.sub)
    obtain ⟨u,r,a⟩ := realize_three p holes hA hT
    have c := real _ _ _ _ _ _ p k (r.widen hA) a e
    rw [ite_eq_left rfl] at c
    exact ⟨u,realize_tags r k (fun _ y => (M.empty_spec _ y).elim),c⟩

  rcases covers B hB α hα with ⟨r,Y,hr,l,b,e⟩|⟨t,Y,h,k,b,e⟩
  · obtain ⟨T,hT,jT⟩ := supply (cls x) r ((mem_quot _ _).mpr ⟨x,rfl⟩) hr
    obtain ⟨ne,t,p,k,holes⟩ := l
    obtain ⟨u,a,s⟩ := realize_three p holes hA hT
    have c := real _ _ _ _ _ _ p k (a.widen hA) s jT
    rw [ite_eq_right ne,read_spec maps.1 e] at c
    exact ⟨u,realize_tags a k b,c⟩
  · obtain ⟨u,a⟩ := realize_any h.1 hA
    have c := high t u h (a.widen hA)
    rw [read_spec maps.2 e] at c
    exact ⟨u,realize_tags a k b,c⟩

theorem assignment_iff (ad : AD M) (hk : InfiniteInitial M κ) (ht : IsTheta M θ)
    (hle : θ = κ ∨ M.mem θ κ) (hn : S (S 1) ≤ n) :
    (∃ W, Witness M n (sumSet M κ) W) ↔ ∃ f g, Roster n κ f g ∧ Covers n κ f g :=
  ⟨fun ⟨_,hw⟩ => to_roster ad hk ht hle hw,
    fun ⟨_,_,m,c⟩ => of_roster ad hk ht hle hn m c⟩

end InvariantsUniversality.Chapter6.InternalJ
