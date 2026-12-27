import IU8101PCore
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E Z U : M.obj}

def ProperRow (M : Model.{u}) (X μ : M.obj) (i : N M) (W : M.obj) :=
  PositiveCut M (read M (read M μ i.v) W) ∧
  PositiveCut M (read M (read M μ i.v) (ClopenDiff M (read M X i.v) W))

theorem properD (X μ : M.obj) {i : Γ → N M} {W : Γ → M.obj} (n : Num A i) (w : V A W) :
    D A (fun t => ProperRow M X μ (i t) (W t)) := by
  have l := (V.const μ).rd n.v
  exact (D.ex ((V.last _).mem (l.rd w).up)).and
    (D.ex ((V.last _).mem (l.rd (vClopenDiff ((V.const X).rd n.v) w)).up))

theorem proper_option (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (i : N M) (h : ¬ RowErgodic M X Dm E μ i) :
    ∃ r, ProperRow M X μ i (optionSet M X Dm C E ν i r) := by
  unfold RowErgodic at h
  push Not at h
  obtain ⟨W,w,e,b,n⟩ := h
  have j := coord_event c.codes i w
  have y : PositiveCut M (read M ν (coordEvent M X i W)) := by
    rw [coordinate_value ad c.codes s m i w,positive_iff];exact b
  obtain ⟨r,t,k⟩ := core_exists ad c.codes s m j y
  let L := optionSet M X Dm C E ν i r
  have z : Event (space M (read M X i.v) (read M Dm i.v)) L := (option_valid ad c s m i r).1
  have u : M.sub L W := by
    intro x hx
    obtain ⟨a,g⟩ := (back_spec (f:=tuple i) (singletonChart X Dm i).defn _ _ _).mp hx
    obtain ⟨tx,l,hl,q',f⟩ := (rowSat_spec _ _ _ _ _ _).mp g
    have v := ((q_eq c.family (single_split i).1 tx hl).mp q') i.v ((single_spec _ _).mpr rfl)
    rw [(tuple_spec _ _).2] at v
    apply (e _ _ a (((mem_part _ _ _ _).mp hl).2 _ ((single_spec _ _).mpr rfl)) v).mpr
    have p := ((good_spec _ _ _ _ _).mp f).2
    by_contra no
    apply (positive_iff _).mp p
    have q : frozen M X (single i) (coreSet M X Dm C r) l = M.empty := by
      apply M.ext
      intro x'
      refine iff_of_false (fun d => ?_) (M.empty_spec _)
      have o := ((coord_spec _ _ _ _).mp (t _ ((frozen_spec _ _ _ _ _).mp d).2)).2
      rw [(patch_spec _ _ _ _).2 _ i.ok,ite_eq_left ((single_spec _ _).mpr rfl)] at o
      exact no o
    rw [q,m.1.empty]
  refine ⟨r,?_,?_⟩
  · obtain ⟨a,d⟩ := good_event ad c.codes s m (single_split i).1 (core_event c.codes r)
    rw [←coordinate_value ad c.codes s m i z]
    apply (positive_iff _).mpr
    intro no
    apply (positive_iff _).mp (d.mp k)
    apply pi_null_sub c.codes (fun _ x => x) m.1 (cylinder_event (single_split i).1 a) (coord_event c.codes i z) _ no
    intro x hx
    obtain ⟨hx',hl⟩ := (back_spec (rest_internal _ _) _ _ _).mp hx
    have t' := ((mem_part _ _ _ _).mp hx').2 _ i.ok
    have q : tuple i (read M x i.v) = rest M (single i) x := by
      apply On.ext (tuple_spec _ _).1 (rest_spec _ _ _).1
      intro j hj
      rw [(rest_spec _ _ _).2 _ hj,(single_spec _ _).mp hj,(tuple_spec _ _).2]
    refine (coord_spec _ _ _ _).mpr ⟨hx',(back_spec (f:=tuple i) (singletonChart X Dm i).defn _ _ _).mpr
      ⟨t',(rowSat_spec _ _ _ _ _ _).mpr ⟨tuple_mem i t',_,rest_mem (single_split i).1 hx',?_,hl⟩⟩⟩
    rw [q]
  have top : Event (space M (read M X i.v) (read M Dm i.v)) (read M X i.v) :=
    open_event (fun _ r' => r') (fun _ _ => ⟨0,fun x _ => x.property⟩)
  apply (positive_iff _).mpr
  intro no
  apply n
  rw [←coordinate_value ad c.codes s m i (diff_event top w)]
  apply pi_null_sub c.codes (fun _ x => x) m.1 (coord_event c.codes i (diff_event top w))
    (coord_event c.codes i (diff_event top z)) _ (by rw [coordinate_value ad c.codes s m i (diff_event top z)]; exact no)
  intro x hx
  rw [coord_spec,clopenDiff_spec] at hx ⊢
  exact ⟨hx.1,hx.2.1,fun l => hx.2.2 (u _ l)⟩

theorem choose_options (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) :
    ∃ W, On M M.omega W ∧ ∀ i : N M, let L := read M W i.v
      Event (space M (read M X i.v) (read M Dm i.v)) L ∧
      Preserved M (read M X i.v) (read M E i.v) L ∧
      (ProperRow M X μ i L ↔ ¬ RowErgodic M X Dm E μ i) := by
  let P := fun i r => ProperRow M X μ i (optionSet M X Dm C E ν i r)
  let T := fun i r => (∃ v, P i v) → P i r
  have d : IU821FO.ChoiceDef M T := by
    intro Δ B i x n v
    exact (D.exR (properD _ _ n.up (vOptionSet _ _ _ _ _ n.up (RV.view (V.last _))))).imp
      (properD _ _ n (vOptionSet _ _ _ _ _ n v))
  have b (i) : ∃ r, T i r := by
    by_cases y : ∃ r, P i r
    · exact ⟨y.choose,fun _ => y.choose_spec⟩
    exact ⟨view M M.empty,fun e => (y e).elim⟩
  obtain ⟨G,g⟩ := IU821FO.real_choice ad d b
  let F := fun x => optionSet M X Dm C E ν (asN M x) (IU821FO.entry M G (asN M x))
  have v : V (base M) F := vOptionSet _ _ _ _ _ (Num.norm (V.root M))
    (IU821FO.entryD (V.const _) (Num.norm (V.root M)))
  refine ⟨_,(tab_spec M.omega v).1,fun i => ?_⟩
  rw [(tab_spec _ v).2 _ i.ok]
  unfold F
  rw [asN_v]
  obtain ⟨e,k⟩ := option_valid ad c s m i (IU821FO.entry M G i)
  refine ⟨e,k,⟨fun y a => ?_,fun h => g i (proper_option ad c s m i h)⟩⟩
  exact (a _ e k).elim ((positive_iff _).mp y.1) ((positive_iff _).mp y.2)

end IU8101.FO.Probability
