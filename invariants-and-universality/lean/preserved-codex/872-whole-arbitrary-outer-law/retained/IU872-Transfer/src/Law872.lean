import Assumptions872
import Cost872
import CodesRK872
import Draw872
import Order872
import Incidence872

namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

/-- One outer-measure-zero test. The quantifier order makes no
simultaneous choice of the covers or the finite counting injections. -/
def AE (I R : V) (p : M.El R → Prop) :=
  ∀ k, M.E k M.N → ∃ O, M.CostCover I R k O ∧ ∀ z, p z ∨ M.E z.val O

namespace Model
variable {M} (h : M.Model) {I J S U X Y g W D q a b : V}

include h in
theorem ae_iff_mass (fg : M.IsFun g X Y) (l : M.LawCode I X g Y W)
    {p : M.El Y → Prop} (cp : M.Internal Y p) :
    M.AE I X (fun z => p (fg.eval z)) ↔ M.Mass Y W p := by
  obtain ⟨A,ha⟩ := cp
  rw [h.law_mass l ha]
  have e (z : M.El X) : p (fg.eval z) ↔ ∃ d, M.App g z.val d ∧ M.E d A := by
    rw [← ha.2]
    constructor
    · exact fun hm => ⟨_,fg.rep.2 z,hm⟩
    · rintro ⟨d,hd,hm⟩
      exact (h.app_unique fg hd (fg.rep.2 z)) ▸ hm
  constructor
  · intro t k hk
    obtain ⟨O,c,v⟩ := t _ hk
    exact ⟨O,c,fun z hz => (v ⟨z,hz⟩).imp_left (e ⟨z,hz⟩).mp⟩
  · intro t k hk
    obtain ⟨O,c,v⟩ := t _ hk
    exact ⟨O,c,fun z => (v z.val z.property).imp_left (e z).mpr⟩

/-- Internal sets I, a, D and q determine the array quotient, the
independent joined draw, and the family of probability-one events. -/
structure ArrayData (D q I a : V) where
  rep : V
  draw : V
  law : V
  subset : M.Sub I M.N
  param : M.IsFun a I h.tape
  cover : M.Cover rep (h.space I h.tape) (h.space I D)
  rep_iff : ∀ c d, M.App rep c d ↔ M.IsFun c I h.tape ∧ M.IsFun d I D ∧ M.Lifts I q c d
  draws : M.IsFun draw (h.space I h.tape) (h.space I D)
  draw_iff : ∀ z d, M.App draw z d ↔ M.IsFun z I h.tape ∧ M.IsFun d I D ∧ M.Draws I q a z d
  full : M.LawCode I (h.space I h.tape) draw (h.space I D) law

theorem array_data (ad : h.AD) (hq : M.Cover q h.tape D)
    (hi : M.Sub I M.N) (ha : M.IsFun a I h.tape) : Nonempty (h.ArrayData D q I a) := by
  obtain ⟨r,hr,tr⟩ := h.array_cover ad (h.sub_count hi) hq
  obtain ⟨g,hg,tg⟩ := h.draw_exists hq ha
  obtain ⟨W,l,_⟩ := h.law_exists I (h.space I h.tape) g (h.space I D)
  exact ⟨⟨r,g,W,hi,ha,hr,tr,hg,tg,l⟩⟩

namespace ArrayData
variable {h} (A : h.ArrayData D q I a) (B : h.ArrayData D q J b)
def Prob (p : M.El (h.space I D) → Prop) :=
  M.AE I (h.space I h.tape) (fun z => p (A.draws.eval z))

theorem exact_mass {p : M.El (h.space I D) → Prop} (hp : M.Internal _ p) :
    A.Prob p ↔ M.Mass _ A.law p := h.ae_iff_mass A.draws A.full hp

def Below (S U : V) :=
  ∃ f, OuterGraph B.cover S f ∧
    ∀ p, RawTest B.cover p → (M.Mass S U (fun s => p (f s)) ↔ B.Prob p)

theorem below_iff : M.RK S (h.space J D) U B.law ↔ B.Below S U := by
  rw [raw_below_iff h B.cover (h.law_typed B.full)]
  unfold RawBelow Below
  apply exists_congr
  intro f
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact iff_congr Iff.rfl (B.exact_mass ((test_iff h B.cover p).mp hp)).symm

def Witness (S U : V) (f : M.El (h.prod S (h.space I D)) → M.El (h.space J D)) :=
  JointGraph h A.cover B.cover S f ∧ ∀ p, RawTest B.cover p →
    (M.Mass S U (fun s => A.Prob (fun x => p (f (h.pack s x)))) ↔ B.Prob p)

theorem witness_raw (f : M.El (h.prod S (h.space I D)) → M.El (h.space J D)) :
    A.Witness B S U f ↔ RawWitness h A.cover B.cover S U A.law B.law f := by
  unfold Witness RawWitness
  apply and_congr_right
  intro hf
  have gf := (joint_graph_iff h A.cover B.cover S f).mp hf
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have cp := (test_iff h B.cover p).mp hp
  have es (s : M.El S) := A.exact_mass (h.inner_section (h.map_pull gf cp) s)
  exact iff_congr (Iff.of_eq (congrArg (M.Mass S U) (funext fun s => propext (es s))))
    (B.exact_mass cp)

variable {T : V}
theorem witness_iff (t : h.Tensor S (h.space I D) U A.law T)
    (f : M.El (h.prod S (h.space I D)) → M.El (h.space J D)) :
    A.Witness B S U f ↔ ∃ v, M.MapRep _ _ f v ∧
      M.Push (h.prod S (h.space I D)) (h.space J D) T v B.law :=
  (A.witness_raw B f).trans (raw_witness_iff h A.cover B.cover t (h.law_typed B.full) f)

theorem rk_iff (t : h.Tensor S (h.space I D) U A.law T) :
    M.RK (h.prod S (h.space I D)) (h.space J D) T B.law ↔
      ∃ f, A.Witness B S U f :=
  (raw_rk_iff h A.cover B.cover t (h.law_typed B.full)).trans
    (exists_congr fun f => (A.witness_raw B f).symm)

theorem every_iff (t : h.Tensor S (h.space I D) U A.law T)
    (P : (M.El (h.prod S (h.space I D)) → M.El (h.space J D)) → Prop) :
    (∀ f, ∀ hf : M.IsFun f (h.prod S (h.space I D)) (h.space J D),
        M.Push (h.prod S (h.space I D)) (h.space J D) T f B.law → P hf.eval) ↔
      ∀ f, A.Witness B S U f → P f :=
  (raw_every_iff h A.cover B.cover t (h.law_typed B.full) P).trans
    (forall_congr' fun f => imp_congr (A.witness_raw B f).symm Iff.rfl)

/-- The entire incidence table in one event. This step still requires
the probability-one family on the input degrees to be an ultrafilter. -/
theorem incidence (ad : h.AD) (u : M.Ultra S U) (w : M.Ultra (h.space I D) A.law)
    (j : M.Sub J M.N) (L f : V) :
    ∃ K, M.Sub K (h.prod I J) ∧ M.Mass S U (fun s => A.Prob (fun d =>
      ∀ i : M.El I, ∀ j : M.El J, M.App K i.val j.val ↔
        M.ComputesAt L f (M.op s.val d.val) i.val j.val)) := by
  obtain ⟨K,sub,full⟩ := h.incidence_table ad u w (h.sub_count A.subset) (h.sub_count j) L f
  refine ⟨K,sub,?_⟩
  let p := fun (s : M.El S) (d : M.El (h.space I D)) =>
    ∀ i : M.El I, ∀ j : M.El J, M.App K i.val j.val ↔
      M.ComputesAt L f (M.op s.val d.val) i.val j.val
  have cp (s) : M.Internal (h.space I D) (p s) := by
    refine h.intro_test _ (fun d => ∀ i, M.E i I → ∀ j, M.E j J →
      (M.App K i j ↔ M.ComputesAt L f (M.op s.val d) i j))
      (by unfold ComputesAt; zf_form) ?_
    intro d
    exact ⟨fun e i j => e i.val i.property j.val j.property,
      fun e i hi j hj => e ⟨i,hi⟩ ⟨j,hj⟩⟩
  have eq : (fun s => A.Prob (p s)) = (fun s => M.Mass (h.space I D) A.law (p s)) :=
    funext fun s => propext (A.exact_mass (cp s))
  exact eq.symm ▸ (show M.Mass S U (fun s => M.Mass (h.space I D) A.law (p s)) from full)

end ArrayData
end Model
end IU872.ZF.Ops
