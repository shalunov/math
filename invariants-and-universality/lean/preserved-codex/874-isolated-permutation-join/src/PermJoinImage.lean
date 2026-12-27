import PermJoinIntegral
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

variable {V₀ Z' bL : M.obj}

include z
theorem member_of_uf (h : uf M X P) : ∃ x, M.mem x X := by
  obtain ⟨x,m,_⟩ := z.large_point h (ZF.large_all h (r:=fun _ => True) (fun _ _ => trivial))
  exact ⟨x,m⟩

/-- This constructs the map and its actual image, without assuming that image
already has the target law. The residual reduction is used on its own carrier. -/
theorem joined_image (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C Z')
    (hi : finite M I) (hj : finite M J)
    (ag : action M C I a G) (ah : action M C J b H)
    (dg : Diagram M I J G H U K L δ) (ind : Induced M H K L F)
    (hx : law M C d I a G X P) (hq : law M C d L bL F Q R) (hy : Quotient M C J H Y)
    (old : rk M Q R S V₀) :
    ∃ e T f W, M.Map e S Q ∧ Image M S V₀ Q e R ∧
      product M S X T ∧ M.Map f T Y ∧ uf M Y W ∧ prodRK M Y W S V₀ X P ∧
      (∀ s, M.mem s S → ∀ p, M.mem p X →
        ∀ x, M.mem x p → ∀ r, M.mem r (M.app e s) →
        ∀ y, tuple M C J y → Together M C b U K L δ x r y → M.mem y (M.app f (M.ordered s p))) ∧
      (∀ A, M.sub A Y → (M.mem A W ↔ Iterated M C d I J a b bL U K L δ A)) ∧
      (law M C d J b H Y W ↔ ∀ A, M.sub A Y →
        (Iterated M C d I J a b bL U K L δ A ↔ FullImage M C d J b A)) := by
  obtain ⟨_,_,_,af⟩ := z.induced_action ah dg.marked dg.rest ind
  obtain ⟨p,m⟩ := member_of_uf z hx.2.1
  obtain ⟨q,n⟩ := member_of_uf z hq.2.1
  obtain ⟨x,v⟩ := has_rep ag hx.1 m
  obtain ⟨r,w⟩ := has_rep af hq.1 n
  obtain ⟨y,yt,_⟩ := assemble z hc dd ml cr (z.kfinite hi) ah.1 dg
    (orbit_tuple hx.1 m v) (orbit_tuple hq.1 n w)
  obtain ⟨o,oy⟩ := z.orbit_exists ah yt
  obtain ⟨T,ht⟩ := z.prod_exists Q X
  obtain ⟨g,hg,k,_⟩ := descent z hc dd ml cr (z.kfinite hi) (z.kfinite hj) ag ah dg ind
    hx.1 hq.1 hy ht ((hy o).mpr ⟨y,yt,oy⟩)
  obtain ⟨e,he,u⟩ := (z.rk_image hq.2.1).mp old
  have tr (A) (s : M.sub A Q) :
      M.mem A R ↔ Large M S V₀ (fun t => M.mem (M.app e t) A) :=
    (u _).trans (and_iff_right s)
  obtain ⟨T',f,W,hT,hf,c,hw,prod,eval⟩ := outer_transport z ht hg hq.2.1 hx.2.1 he tr
  have test (A) (s : M.sub A Y) : M.mem A W ↔ Iterated M C d I J a b bL U K L δ A :=
    (eval A).trans ((and_iff_right s).trans
      (iterated_integral z hc dd ml cr (z.kfinite hi) (z.kfinite hj) ag ah dg ind
        hx hq hy ht hg k s))
  refine ⟨e,T',f,W,he,u,hT,hf,hw,prod,?_,test,?_⟩
  · intro s t p' a' x' m' r' n' y' h' k'
    rw [c s t p' a']
    exact k _ (he.2 _ t).1 _ a' _ m' _ n' _ h' k'
  · rw [ZF.law_iff,and_iff_right hy,and_iff_right hw]
    exact forall_congr' fun _ => forall_congr' fun s => iff_congr (test _ s) Iff.rfl

/-- The sign of the missing comparison can be fixed in advance. For full
ultrafilters it is enough to transport all *target*-full events. -/
theorem uf_equal (u : uf M Y W) (v : uf M Y P)
    (h : ∀ A, M.sub A Y → M.mem A W → M.mem A P) : W = P := by
  refine z.subset_ext u.1 v.1 ?_
  intro A m
  have s := (z.power_spec _ _).mp m
  refine ⟨h _ s,fun a' => ?_⟩
  rcases u.2.2.2.2.2 A s with t|⟨D,w,e⟩
  · exact t
  have k := h _ (z.powerset_uf u w) w
  obtain ⟨B,p',q⟩ := v.2.2.2.2.1 A D a' k
  have b' := z.empty_ext (A:=B) (fun i n => ((e i).mp ((q _).mp n).2).2 ((q _).mp n).1)
  exact False.elim (v.2.2.1 (b' ▸ p'))
end IU874.PermJoin
