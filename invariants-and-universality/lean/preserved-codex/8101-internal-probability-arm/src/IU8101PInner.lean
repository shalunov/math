import IU8101PCompact
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν L F Z U : M.obj}

theorem approx_outside (ad : AD M) (l : Rows M L) (f : Native M F) :
    ∃ G, ∀ n : N M, OpenAbove M F (read M G n.v) ∧
      M.sub (read M (joint M L) (read M G n.v)) (CutAdd M (read M (joint M L) F)
        (RationalCut M (qRead M n.v))) := by
  let T := tab M M.omega (fun _ => F)
  let H := tab M M.omega (fun i => i)
  have t := tab_spec M.omega (V.const (A:=base M) F)
  have e : IU882.Maps M M.omega (M.power (IU882.C M)) T := ⟨t.1,fun i h => by
    unfold T
    rw [t.2 i h,M.power_spec]
    exact native_event f⟩
  have w := numeric_product_content l.coded
  obtain ⟨G,g⟩ := coded_open_approximants (H:=H) ad w e
  refine ⟨G,fun n => ?_⟩
  have b := g n
  unfold T H at b
  rw [t.2 _ n.ok,(tab_spec _ (V.root M)).2 _ n.ok] at b
  refine ⟨b.1,?_⟩
  unfold joint
  rw [actualMeasure_read _ (actualBorel_open b.1.1),outer_agrees_open w b.1.1,actualMeasure_read _ f]
  exact b.2

theorem outer_small (m : BorelProbability M ν) (f : Native M F) (u : Native M U)
    (h : M.sub F U) {x : M.obj} (b : M.mem x (CutOne M))
    (a : M.sub (read M ν U) (CutAdd M (read M ν F) (RationalCut M (qRead M x)))) :
    ¬ M.mem x (read M ν (ClopenDiff M U F)) := by
  have k := (rationalCut_spec _ _).mp b
  have r : M.sub (RationalCut M (qRead M x)) (CutOne M) := by
    intro i j
    obtain ⟨e,y⟩ := (rationalCut_spec _ _).mp j
    exact (rationalCut_spec _ _).mpr ⟨e,qLt_trans y k.2⟩
  have d := borel_diff_two u f
  rw [native_diff_add m u f h,cutAdd_comm (m.1.2 _ f) (rationalCut_mem _)] at a
  have t := bounded_cut_cancel _ _ _ (m.1.2 _ d) (rationalCut_mem _) (m.1.2 _ f)
    (probability_cut_bounded m d) r (probability_cut_bounded m f) a
  exact fun g => qLt_irrefl _ ((rationalCut_spec _ _).mp (t _ g)).2

theorem pull_image (p : Codes M X Dm C R) (z : M.sub Z (Part M X M.omega)) (x : M.obj) :
    M.mem x Z ↔ M.mem x (Part M X M.omega) ∧ M.mem (pack M Dm C M.omega x)
      (back M (supported M X Dm C) (projection M X Dm C M.omega) Z) := by
  rw [back_spec (proj_internal _ _ _ _)]
  by_cases hx : M.mem x (Part M X M.omega)
  · have r := (support_range p _).mpr ⟨x,hx,rfl⟩
    have l : rest M M.omega x = x :=
      On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hx).1 (rest_spec _ _ _).2
    rw [and_iff_right hx,and_iff_right r,projection,unpack_pack p (fun _ h => h) hx,l]
  exact iff_of_false (fun h => hx (z _ h)) (fun h => hx h.1)

theorem inner_borel (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (z : Event (piChart M X Dm M.omega) Z) : ∃ B O, Witnesses M X Dm ν Z B O := by
  have a : M.sub M.omega M.omega := fun _ h => h
  let L := bank M X Dm C μ
  let Y := back M (supported M X Dm C) (projection M X Dm C M.omega) Z
  have y : Native M Y := proj_native p a z
  have top : Native M (IU882.C M) := (actualBorel_sigma M).2.1
  let F := ClopenDiff M (IU882.C M) Y
  have f : Native M F := borel_diff_two top y
  obtain ⟨G,g⟩ := approx_outside ad (bank_rows p s) f
  let K := fun i => ClopenDiff M (IU882.C M) (read M G i)
  let B := fun i => back M (Part M X M.omega) (pack M Dm C M.omega) (K i)
  have v : V (base M) K := vClopenDiff (V.const _) ((V.const _).rd (V.root M))
  have w : V (base M) B := vPart (V.const _) (((pi_stream p M.omega).defn (V.last _)).mem v.up.up)
  have b := tab_spec M.omega w
  have d := tab_spec M.omega (vOpenList X Dm C v)
  have k (i : N M) : M.sub (K i.v) Y := by
    intro t h
    obtain ⟨j,r⟩ := (clopenDiff_spec _ _ _).mp h
    by_contra l
    exact r ((g i).1.2 _ ((clopenDiff_spec _ _ _).mpr ⟨j,l⟩))
  have j (i : N M) : Delta M X Dm (read M (tab M M.omega B) i.v)
      (read M (tab M M.omega (fun l => openList M X Dm C (K l))) i.v) ∧
      M.sub (read M (tab M M.omega B) i.v) Z := by
    rw [b.2 _ i.ok,d.2 _ i.ok]
    refine ⟨closed_delta p (borel_diff_two top (actualBorel_open (g i).1.1))
      (fun _ h => ((back_spec (proj_internal _ _ _ _) _ _ _).mp (k i _ h)).1) ?_,?_⟩
    · intro x hx
      have u : M.mem x.v (read M G i.v) := by
        by_contra no
        exact hx ((clopenDiff_spec _ _ _).mpr ⟨(IU882.C_spec _).mpr ⟨x,rfl⟩,no⟩)
      obtain ⟨n,t⟩ := (g i).1.1.2 x u
      exact ⟨n,fun r l h => ((clopenDiff_spec _ _ _).mp h).2 (t r l)⟩
    intro x hx
    exact (pull_image p z.1 _).mpr (((back_spec (pi_stream p _).defn _ _ _).mp hx).imp_right (k i _))
  obtain ⟨T,t,l⟩ := event_join (fun i => (j i).1.1)
  refine ⟨_,_,b.1,d.1,j,_,diff_event z t,?_,fun x h r => (l x).mp (by
    by_contra no
    exact r ((clopenDiff_spec _ _ _).mpr ⟨h,no⟩))⟩
  apply M.ext
  intro x
  refine ⟨fun h => False.elim ?_,fun hx => (M.empty_spec x hx).elim⟩
  have u := pi_bound p a m.1 (diff_event z t) x h
  let q := qRead M x
  let i := cp q.num q.den
  have eq : i.v = x := qCode_read ((rationalCut_spec _ _).mp u).1
  have r := g i
  rw [eq] at r
  have o := actualBorel_open r.1.1
  have e := borel_diff_two o f
  apply outer_small ((bank_rows p s).law ad) f o r.1.2 u r.2
  rw [←packed_joint ad p s m e]
  refine pi_mono p a m.1 (diff_event z t) (stream_native (pi_stream p _) e) ?_ _ h
  intro w hw
  obtain ⟨hz,nt⟩ := (clopenDiff_spec _ _ _).mp hw
  obtain ⟨hw',hy⟩ := (pull_image p z.1 _).mp hz
  refine (back_spec (pi_stream p _).defn _ _ _).mpr ⟨hw',(clopenDiff_spec _ _ _).mpr
    ⟨?_,fun l' => ((clopenDiff_spec _ _ _).mp l').2 hy⟩⟩
  by_contra no
  apply nt
  apply (l _).mpr
  refine ⟨i,?_⟩
  rw [b.2 _ i.ok,eq]
  exact (back_spec (pi_stream p _).defn _ _ _).mpr ⟨hw',(clopenDiff_spec _ _ _).mpr
    ⟨(IU882.C_spec _).mpr ⟨packed M _ _ _ _,rfl⟩,no⟩⟩

end IU8101.FO.Probability
