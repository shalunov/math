import IU324Bound
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {j n w v e l t i : M.obj} {m k r : N M}

def Venn (M : Model.{u}) (j w : M.obj) :=
  ∀ d, M.sub d j → ∃ B, M.mem B (space M) ∧
    ∀ z, M.mem z B → ∀ i, M.mem i j → (M.mem z (read M w i) ↔ M.mem i d)

def booleanForm (k : N M) : Form M where
  n := k
  car := M.power k.v
  bounds := subrefl _
  bot := (M.power_spec _ _).mpr (emsub _)
  top := (M.power_spec _ _).mpr (subrefl _)
  inf := fun hx _ => (M.power_spec _ _).mpr (subtrans (cap_sub _ _) ((M.power_spec _ _).mp hx))

theorem pools (j : N M) : ∃ w, Tuple M j.v w ∧ Venn M j.v w := by
  let X := booleanForm j
  obtain ⟨L,k,h⟩ := X.small.cover
  let w := switch X L k M.empty M.empty M.empty
  refine ⟨w,switch_tuple _ _ _ _ _ _,fun d sd => ?_⟩
  obtain ⟨p,hp,e⟩ := h d ((M.power_spec _ _).mpr sd)
  have hd : M.mem (read M L p.v) X.car := e.symm ▸ (M.power_spec _ _).mpr sd
  let v := fun x => singletonReal (cp p (asN M x))
  have dv : V (base M) v := by unfold v; so
  let B := img M M.omega v
  have list : Listed M B := by
    have real (x) (hx : M.mem x B) : M.sub x M.omega := by
      obtain ⟨z,_,rfl⟩ := (mem_img _ dv _).mp hx
      exact single_real _
    refine ⟨fun x hx => (M.power_spec _ _).mpr (real x hx),graph M M.omega v,fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨z,hz,eq⟩ := (mem_img _ dv _).mp hx
      exact ⟨real x hx,⟨z,hz⟩,(read_graph dv hz).trans eq.symm⟩
    · rintro ⟨_,u,rfl⟩
      exact (mem_img _ dv _).mpr ⟨_,u.ok,read_graph dv u.ok⟩
  have ev (u : N M) : read M (graph M M.omega v) u.v = singletonReal (cp p u) := by
    rw [read_graph dv u.ok]
    simp only [v,asN_v]
  have inf : Endless M B := by
    refine ⟨graph M M.omega v,fun u => (mem_img _ dv _).mpr ⟨_,u.ok,read_graph dv u.ok⟩,
      fun u t ht => ?_⟩
    rw [ev,ev] at ht
    exact (cp_inj (single_inj ht)).2
  refine ⟨B,(space_iff _).mpr ⟨list,inf⟩,fun z hz i hi => ?_⟩
  obtain ⟨x,_,rfl⟩ := (mem_img _ dv _).mp hz
  exact (pixel X L k _ _ _ (v x) hi).trans
    ((fixed_ink _ _ hp hd _ _ _ _ _).trans (by rw [e]))

theorem block_point (h : M.mem a (space M)) : Pos M a := by
  obtain ⟨_,f,rng,_⟩ := (space_iff _).mp h
  exact ⟨_,rng 0⟩

theorem space_hat (h : M.mem a (space M)) : M.mem a (hat M) :=
  (hat_iff _).mpr ((space_iff _).mp h).1

theorem Venn.at_col (h : Venn M j w) (s : M.sub a j) :
    ∃ z, M.sub z M.omega ∧ col M j w z = a := by
  obtain ⟨B,hB,hit⟩ := h _ s
  obtain ⟨z,hz⟩ := block_point hB
  refine ⟨z,(M.power_spec _ _).mp (((space_iff _).mp hB).1.1 _ hz),M.ext _ _ fun i => ?_⟩
  rw [mem_col]
  exact ⟨fun t => (hit _ hz _ t.1).mp t.2,fun t => ⟨s _ t,(hit _ hz _ (s _ t)).mpr t⟩⟩

theorem Venn.distinct (h : Venn M j w) : Distinct M j w := by
  intro i k hi hk eq
  have sub : M.sub (M.singleton i) j := fun _ t => ((single _ _).mp t).symm ▸ hi
  obtain ⟨B,hB,hit⟩ := h _ sub
  obtain ⟨z,hz⟩ := block_point hB
  have p := (hit _ hz _ hi).mpr ((single _ _).mpr rfl)
  rw [eq] at p
  exact ((single _ _).mp ((hit _ hz _ hk).mp p)).symm

theorem Venn.inj (h : Venn M j w) (ha : M.mem a (parts M j)) (hb : M.mem b (parts M j))
    (e : decode M w a = decode M w b) : a = b := by
  have one (x y) (hx : M.mem x (parts M j)) (hy : M.mem y (parts M j))
      (eq : decode M w x = decode M w y) : M.sub x y := by
    obtain ⟨s,p⟩ := (parts_iff _ _).mp hx
    obtain ⟨t,q⟩ := (parts_iff _ _).mp hy
    obtain ⟨z,_,k⟩ := h.at_col t
    have hz : M.mem z (decode M w y) := (incidence _ t q _).mpr (by rw [k]; exact subrefl _)
    rw [← eq] at hz
    exact (congrArg (M.sub x) k).mp ((incidence _ s p _).mp hz)
  exact subeq (one _ _ ha hb e) (one _ _ hb ha e.symm)

theorem Venn.indispensable (h : Venn M j w) : basis M (cl M (push M w j)) = push M w j := by
  refine subeq (IU324AD.indispensable _) ?_
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp hx
  refine (basis_iff _ _).mpr ⟨sub_cl _ _ (pushed w hi),fun d sd pd e => ?_⟩
  obtain ⟨y,hy⟩ := pd
  obtain ⟨b,s,p,rfl⟩ := (indexed_iff _ _ _).mp (sd _ hy)
  have sub : M.sub (M.singleton i) j := fun _ t => ((single _ _).mp t).symm ▸ hi
  obtain ⟨z,_,ez⟩ := h.at_col sub
  have hz := ((mem_col _ _ _ _).mp
    (show M.mem i (col M j w z) from by rw [ez]; exact (single _ _).mpr rfl)).2
  rw [e] at hz
  have sb := (incidence w s p z).mp ((meet_iff ⟨_,hy⟩ z).mp hz _ hy)
  rw [ez] at sb
  obtain ⟨u,hu⟩ := p
  have eq := subeq sb (fun x hx => ((((single i x).mp hx).trans
    ((single i u).mp (sb u hu)).symm).symm ▸ hu))
  rw [eq,push_single,meet_one] at hy
  exact hy

theorem Thinning.prescribed (H : Thinning M t e l g) (ha : M.mem a (hat M)) :
    M.mem (read M g a) (push M t (space M)) := by
  rw [H.ev _ ha]
  exact pushed t ((IU322.Internal.copy_injection M H.setup).2.1 _ ha)

theorem Thinning.full (H : Thinning M t e l g) (hw : Tuple M j w) (p : Venn M j w) :
    Venn M j (liftTuple M g j w) := by
  intro a sa
  obtain ⟨z,hz,ez⟩ := p.at_col sa
  obtain ⟨B,hB,b⟩ := H.venn ((M.power_spec _ _).mpr hz)
  refine ⟨B,hB,fun x hx i hi => ?_⟩
  rw [lift_read _ _ hi,b x hx _ ((hat_iff _).mpr (hw.2 _ hi)),← ez,mem_col,and_iff_right hi]

theorem Thinning.all_meets (H : Thinning M t e l g) (hw : Tuple M j w)
    (ha : M.mem a (parts M j)) :
    decode M (liftTuple M g j w) a = read M g (decode M w a) ∧
    M.mem (decode M (liftTuple M g j w) a) (push M t (space M)) := by
  obtain ⟨s,p⟩ := (parts_iff _ _).mp ha
  have sub : M.sub (push M w a) (hat M) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp hx
    exact (hat_iff _).mpr (hw.2 _ (s _ hi))
  have eq : push M (liftTuple M g j w) a = push M g (push M w a) := by
    apply M.ext
    intro z
    rw [push_iff,push_iff]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨_,pushed w hi,lift_read _ _ (s _ hi)⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp hx
      exact ⟨_,hi,(lift_read _ _ (s _ hi)).symm⟩
  have pos := (pos_push w _).mpr p
  rw [decode,eq,← H.commutes pos sub]
  exact ⟨rfl,H.prescribed (small_meet pos sub)⟩

end IU324AD
