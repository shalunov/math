import IU8101PPositive
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ G E : M.obj}

theorem rect_cross (a : Split M I J) (X G : M.obj) (n : N M) :
    rect M X M.omega G n = cross M X I J (rect M X I G n) (rect M X J G n) := by
  apply M.ext
  intro z
  rw [cross_spec]
  by_cases h : M.mem z (Part M X M.omega)
  · rw [and_iff_right h,rest_rect a h]
  exact iff_of_false (fun t => h ((rect_spec _ _ _ _ _).mp t).1) (fun t => h t.1)

def basic (M : Model.{u}) (X Dm C : M.obj) (k : N M) :=
  Chart.part M (Part M X M.omega) fun x => piBoxBits M M.omega (pack M Dm C M.omega x) k

theorem basic_spec (X Dm C : M.obj) (k : N M) (x : M.obj) :
    M.mem x (basic M X Dm C k) ↔ M.mem x (Part M X M.omega) ∧ piBallBox M Dm C M.omega x k :=
  (Chart.part_spec (pibox_d M.omega (packV (V.const _) (V.const _) (V.const _) (V.root M))
    (Num.const _)) _).trans (and_congr_right fun _ => pibox_packed _ _ _ _ _ _)

theorem basic_rect (p : Codes M X Dm C R) (k : N M) :
    ∃ G, Factors M X Dm M.omega G ∧ basic M X Dm C k = rect M X M.omega G (lo k) := by
  let j := fun i : N M => cp (lo k) (look (hi k) i)
  let F := fun i : N M => Chart.part M (read M X i.v) fun y =>
    M.mem (j i).v (code M (read M Dm i.v) (read M C i.v) y)
  have v : V (base M) (fun z => F (asN M z)) := by
    have i := Num.norm (V.root M)
    apply vPart ((V.const _).rd i.v)
    exact ((Num.const (lo k)).cp ((Num.const (hi k)).look i.up.up)).v.mem
      (codeV ((V.const _).rd i.v.up.up) ((V.const _).rd i.v.up.up) (V.last _))
  let G := tab M M.omega fun z => F (asN M z)
  obtain ⟨b,e⟩ := tab_spec M.omega v
  have r (i : N M) : read M G i.v = F i := by unfold G;rw [e _ i.ok,asN_v]
  refine ⟨G,⟨b,fun i => ?_,fun i h => (h i.ok).elim⟩,?_⟩
  · rw [r]
    exact event_cut ((code_stream (p.atCoord i)).bits (j i))
  have h (i : N M) (y : M.obj) : M.mem y (read M G i.v) ↔ M.mem y (read M X i.v) ∧
      Close M (read M Dm i.v) (lo k) y (read M (read M C i.v) (look (hi k) i).v) := by
    rw [r]
    exact (Chart.part_spec ((code_stream (p.atCoord i)).bits (j i)).1 _).trans
      (and_congr_right fun _ => code_bit _ _ _ _ _ _)
  apply M.ext
  intro x
  rw [basic_spec,rect_spec]
  apply and_congr_right
  intro hx
  have u := ((mem_part _ _ _ _).mp hx).2
  exact ⟨fun l i t hi => (h i _).mpr ⟨u _ hi,l i hi t⟩,fun l i hi t => ((h i _).mp (l i t hi)).2⟩

theorem empty_detects (a : Split M I J)
    (m : ProductLaw M X Dm μ M.omega ν) (h : ProductLaw M X Dm μ I ξ)
    (t : ProductLaw M X Dm μ J ζ) (p : Codes M X Dm C R) (s : Supplied M X Dm μ) :
    Detects M X I J ν ξ ζ M.empty := by
  have e (K : M.obj) : Event (piChart M X Dm K) M.empty :=
    open_event (fun _ b => (M.empty_spec _ b).elim) (fun _ b => (M.empty_spec _ b).elim)
  have d := cross_detects p s a m h t (e I) (e J)
  have q : cross M X I J M.empty M.empty = M.empty := M.ext _ _ fun x =>
    (cross_spec _ _ _ _ _ _).trans (iff_of_false (fun w => M.empty_spec _ w.2.1) (M.empty_spec _))
  rwa [q] at d

theorem open_detects (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : Split M I J) (m : ProductLaw M X Dm μ M.omega ν)
    (h : ProductLaw M X Dm μ I ξ) (t : ProductLaw M X Dm μ J ζ)
    (b : M.sub E (Part M X M.omega)) (o : (piChart M X Dm M.omega).IsOpen
      ((piChart M X Dm M.omega).test E)) : Detects M X I J ν ξ ζ E := by
  let F := fun k : N M => if piContained M X Dm C M.omega E k then basic M X Dm C k else M.empty
  have v : V (base M) (fun z => F (asN M z)) := by
    have k := Num.norm (V.root M)
    apply V.ite (picontained_d _ _ _ _ _ k) _ (V.const _)
    apply vPart (V.const _)
    exact pibox_d _ (packV (V.const _) (V.const _) (V.const _) (V.last _)) k.up.up
  let G := tab M M.omega fun i => F (asN M i)
  have r (i : N M) : read M G i.v = F i := by
    unfold G
    rw [(tab_spec _ v).2 _ i.ok,asN_v]
  have l (i : N M) : Event (piChart M X Dm M.omega) (read M G i.v) ∧
      Detects M X I J ν ξ ζ (read M G i.v) := by
    rw [r]
    unfold F
    split
    · obtain ⟨H,g,q⟩ := basic_rect p i
      rw [q]
      refine ⟨rect_borel p g _,?_⟩
      rw [rect_cross a]
      exact cross_detects p s a m h t (restricted_rect p g _ _) (restricted_rect p g _ _)
    exact ⟨open_event (fun _ u => (M.empty_spec _ u).elim) (fun _ u => (M.empty_spec _ u).elim),
      empty_detects a m h t p s⟩
  refine union_detects ad p s a m h t (fun i => (l i).1) (open_event b o) ?_ (fun i => (l i).2)
  intro x
  constructor
  · intro e
    obtain ⟨k,c,v'⟩ := (pibox_neighborhood p o (b x e)).mp e
    refine ⟨k,?_⟩
    rw [r];unfold F;rw [ite_eq_left c,basic_spec]
    exact ⟨b x e,(pibox_packed _ _ _ _ _ _).mp v'⟩
  rintro ⟨i,u⟩
  rw [r] at u;unfold F at u
  split at u
  · rename_i w
    obtain ⟨k,y⟩ := (basic_spec _ _ _ _ _).mp u
    exact w x k y
  exact (M.empty_spec _ u).elim

end IU8101.FO.Probability
