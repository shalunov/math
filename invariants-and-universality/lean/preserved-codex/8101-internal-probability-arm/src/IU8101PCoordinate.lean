import IU8101PIntegral
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I J μ ν ξ ζ E U : M.obj}

def coordEvent (M : Model.{u}) (X : M.obj) (i : N M) (U : M.obj) :=
  back M (Part M X M.omega) (fun x => read M x i.v) U

theorem coord_spec (X : M.obj) (i : N M) (U x : M.obj) :
    M.mem x (coordEvent M X i U) ↔ M.mem x (Part M X M.omega) ∧ M.mem (read M x i.v) U :=
  back_spec (f:=fun x => read M x i.v) (fun v => v.rd (V.const _)) _ _ _

theorem coord_event (p : Codes M X Dm C R) (i : N M)
    (u : Event (space M (read M X i.v) (read M Dm i.v)) U) :
    Event (piChart M X Dm M.omega) (coordEvent M X i U) := by
  refine ⟨fun x h => ((coord_spec _ _ _ _).mp h).1,fun S σ => ?_⟩
  obtain ⟨H,b,k⟩ := (coordinate p i i.ok).preimage u.2 S σ
  exact ⟨H,b,fun x => (k x).trans
    ((coord_spec X i U x.val).trans (and_iff_right x.property)).symm⟩

theorem coordinate_value (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (i : N M)
    (u : Event (space M (read M X i.v) (read M Dm i.v)) U) :
    read M ν (coordEvent M X i U) = read M (read M μ i.v) U := by
  let F := coded M (read M X i.v) (read M Dm i.v) (read M C i.v) U
  have v : Native M F := coded_native (p.atCoord i) u
  have q : coordEvent M X i U = back M (Part M X M.omega) (pack M Dm C M.omega) (rowTest M i F) := by
    apply M.ext
    intro x
    rw [coord_spec,back_spec (pi_stream p _).defn,rowTest_spec,slice_pack _ _ _ _ _ i.ok]
    apply and_congr_right
    intro hx
    have b := ((mem_part _ _ _ _).mp hx).2 _ i.ok
    unfold F
    rw [coded_spec,image_iff,point_code (p.atCoord i) b]
    exact (and_iff_right (show M.mem (pack M Dm C M.omega x) (IU882.C M) from
      (IU882.C_spec _).mpr ⟨packed M _ _ _ _,rfl⟩)).symm.trans
      (and_congr_right fun _ => ⟨fun k => ⟨⟨_,b,rfl⟩,k⟩,And.right⟩)
  rw [q,packed_joint ad p s m (rowTest_native _ v),marginal ad (bank_rows p s) v]
  exact ((bank_product ad p s).2.1 i).2.2 _ u

def single (i : N M) := Chart.part M M.omega fun x => x = i.v
def others (i : N M) := Chart.part M M.omega fun x => ¬ x = i.v

theorem single_spec (i : N M) (x : M.obj) : M.mem x (single i) ↔ x = i.v :=
  (Chart.part_spec ((V.root M).eq (V.const i.v)) x).trans ⟨And.right,fun h => ⟨h ▸ i.ok,h⟩⟩

theorem others_spec (i : N M) (x : M.obj) : M.mem x (others i) ↔ M.mem x M.omega ∧ x ≠ i.v :=
  Chart.part_spec ((V.root M).eq (V.const i.v)).neg x

theorem single_split (i : N M) : Split M (single i) (others i) :=
  ⟨fun x h => ((single_spec _ _).mp h).symm ▸ i.ok,fun x => by rw [single_spec,others_spec]⟩

theorem others_split (i : N M) : Split M (others i) (single i) := by
  refine ⟨fun _ h => ((others_spec _ _).mp h).1,fun x => ?_⟩
  rw [single_spec,others_spec]
  exact ⟨fun h => ⟨h ▸ i.ok,fun v => v.2 h⟩,fun t => by by_contra g;exact t.2 ⟨t.1,g⟩⟩

def tuple (i : N M) (x : M.obj) := tab M (single i) fun _ => x

theorem tuple_spec (i : N M) (x : M.obj) : On M (single i) (tuple i x) ∧ read M (tuple i x) i.v = x := by
  have s := tab_spec (single i) (V.const x : V (base M) _)
  exact ⟨s.1,s.2 _ ((single_spec _ _).mpr rfl)⟩

theorem tuple_mem (i : N M) {x : M.obj} (b : M.mem x (read M X i.v)) :
    M.mem (tuple i x) (Part M X (single i)) := by
  refine (mem_part _ _ _ _).mpr ⟨(tuple_spec _ _).1,fun j hj => ?_⟩
  rwa [(single_spec _ _).mp hj,(tuple_spec _ _).2]

def singletonChart (X Dm : M.obj) (i : N M) :
    Chart.Continuous (space M (read M X i.v) (read M Dm i.v)) (piChart M X Dm (single i)) where
  map := fun x => ⟨_,tuple_mem _ x.property⟩
  raw := tuple i
  defn := fun v => vTab (V.const _) v.up.up.up
  correct := fun _ => rfl
  mod := by
    intro x n
    refine ⟨n,fun y h j u _ => ?_⟩
    have q := N.ext ((single_spec _ _).mp u)
    change Close M _ _ (read M (tuple i x.val) j.v) (read M (tuple i y.val) j.v)
    rwa [q,(tuple_spec _ _).2,(tuple_spec _ _).2]

theorem single_event (i : N M) (e : Event (piChart M X Dm (single i)) U) :
    Event (space M (read M X i.v) (read M Dm i.v)) (back M (read M X i.v) (tuple i) U) := by
  let v := singletonChart X Dm i
  refine ⟨fun _ h => ((back_spec v.defn _ _ _).mp h).1,fun S σ => ?_⟩
  obtain ⟨H,y,k⟩ := v.preimage e.2 S σ
  exact ⟨H,y,fun x => (k x).trans
    ((back_spec v.defn _ U x.val).trans (and_iff_right x.property)).symm⟩

theorem single_value (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (i : N M)
    (h : ProductLaw M X Dm μ (others i) ξ) (t : ProductLaw M X Dm μ (single i) ζ)
    (e : Event (piChart M X Dm (single i)) U) :
    read M ζ U = read M (read M μ i.v) (back M (read M X i.v) (tuple i) U) := by
  have q : cylinder M X (single i) U = coordEvent M X i (back M (read M X i.v) (tuple i) U) := by
    apply M.ext
    intro z
    rw [cylinder,back_spec (rest_internal _ _),coord_spec,back_spec (f:=tuple i) (singletonChart X Dm i).defn]
    apply and_congr_right
    intro k
    have l : rest M (single i) z = tuple i (read M z i.v) := by
      apply On.ext (rest_spec _ _ _).1 (tuple_spec _ _).1
      intro j hj
      rw [(rest_spec _ _ _).2 _ hj,(single_spec _ _).mp hj,(tuple_spec _ _).2]
    rw [l,and_iff_right (((mem_part _ _ _ _).mp k).2 _ i.ok)]
  rw [←cylinder_value p s (single_split i) m t h e,q,coordinate_value ad p s m i (single_event i e)]

end IU8101.FO.Probability
