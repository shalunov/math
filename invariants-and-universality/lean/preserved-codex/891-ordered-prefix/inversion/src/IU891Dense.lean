import IU891Window
import IU882Quotient

/-! A single internal code of dense opens for *all* oracle outputs below
a fixed degree. The predicate used in the quotient event quantifies over
every representative of an eventual-equality class. -/
open IU16410 IU823FO IU823FO.Machine IU881 Classical
noncomputable section
namespace IU891
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

def Align (M : Model.{u}) (d q : M.obj) :=
  ∀ v t : Real M, below M (degree v) d → M.mem t.v q → Often v t

theorem alignD {f g : Γ → M.obj} (u : V A f) (v : V A g) :
    D A (fun a => Align M (f a) (g a)) := by
  unfold Align
  apply D.allR
  apply D.allR
  have x := (RV.view (V.last A)).up
  have y := RV.view (V.last A.up)
  exact (belowD (V.degree x) u.up.up).imp ((y.v.mem v.up.up).imp (oftenD x y))

theorem bit_iff {x y : Real M} {j : N M} (e : bit x j = bit y j) :
    M.mem j.v x.v ↔ M.mem j.v y.v := by
  unfold bit at e
  by_cases a : M.mem j.v x.v <;> by_cases b : M.mem j.v y.v <;>
    simp [a,b,nz,Ne.symm nz] at e ⊢

def Req (x : Real M) (n w : N M) :=
  ∃ p, hi n ≤ p ∧ window p p < lo w ∧
    ∀ j, j ≤ p → bool (look w (window p j)) = bit (downReal M x (lo n)) (window p j)

theorem reqD {i j : Γ → N M} (x : Real M) (u : Num A i) (v : Num A j) :
    D A (fun a => Req x (i a) (j a)) := by
  unfold Req window
  apply D.exN
  apply D.and
  · fw
  apply D.and
  · fw
  apply D.allN
  apply D.imp
  · fw
  apply Num.eq
  · fw
  · exact bitV (downV (RV.const _) u.lo.up.up)
      ((Num.norm (V.last A)).up.s.add (Num.norm (V.last A.up)))

theorem req_code (x : Real M) :
    ∃ O : Real M, ∀ n w : N M, M.mem (cp n w).v O.v ↔ Req x n w := by
  let P := fun z => ∃ n w : N M, asN M z = cp n w ∧ Req x n w
  have d : D (base M) P := by
    unfold P
    apply D.exN
    apply D.exN
    apply D.and
    · fd
    · exact reqD x (Num.norm (V.last _)).up (Num.norm (V.last _))
  obtain ⟨O,e⟩ := sep M.omega d
  refine ⟨⟨O,fun _ h => ((e _).mp h).1⟩,fun n w => ?_⟩
  change M.mem _ O ↔ _
  rw [e,and_iff_right (cp n w).ok]
  unfold P
  rw [asN_v]
  refine ⟨?_,fun h => ⟨n,w,rfl,h⟩⟩
  rintro ⟨i,j,u,h⟩
  obtain ⟨rfl,rfl⟩ := cp_inj u
  exact h

theorem req_dense (x : Real M) (n k : N M) (r : Real M) :
    ∃ y : Real M, (∀ i, i < k → bit r i = bit y i) ∧
      ∃ w, Req x n w ∧ IU882.Cylinder w y := by
  let p := plus (hi n) k
  let v := downReal M x (lo n)
  let f := fun i => if i < k then bit r i else bit v i
  have hf : Inside f := by apply graph_exists; unfold f bit; fw
  let y := tape f
  let l := S (window p p)
  let w := tab l (bit y)
  have len : lo w = l := lo_tab _ _
  refine ⟨y,fun i hi => ?_,w,⟨p,leP _ _,?_,fun j hj => ?_⟩,fun i hi => ?_⟩
  · rw [show bit y i = bool (f i) from hf.bit_tape i]
    simp only [f,ite_eq_left hi,bit_bool]
  · rw [len]
    exact next _
  · have hjl : window p j < l := ltS.mpr (window_mono p hj)
    have hk : k ≤ window p j := ll (leQ _ _) (le_of_lt (window_late p j))
    rw [show look w (window p j) = bit y (window p j) from look_tab (bitIn y) hjl,
        bit_bool,show bit y (window p j) = bool (f _) from hf.bit_tape _]
    simp only [f,ite_eq_right (nlt hk),bit_bool,v]
  · rw [len] at hi
    rw [show look w i = bit y i from look_tab (bitIn y) hi,bit_bool]

theorem residual_align (x : Real M) :
    IU882.Comeager M (fun y => Align M (degree x) (IU882.cls y)) := by
  obtain ⟨O,code⟩ := req_code x
  refine ⟨O,fun n k r => ?_,fun y good v t hv ht k => ?_⟩
  · obtain ⟨z,a,w,b,c⟩ := req_dense x n k r
    exact ⟨z,a,w,(code n w).mpr b,c⟩
  · obtain ⟨i,hi⟩ := down_surj ((below_deg _ _).mp hv)
    obtain ⟨r,er,m,hm⟩ := (IU882.cls_spec y _).mp ht
    obtain rfl := Real.ext er
    obtain ⟨w,hw,cy⟩ := good (cp i (plus k m))
    have q := (code _ _).mp hw
    unfold Req at q
    rw [hi_cp,lo_cp,hi] at q
    obtain ⟨p,hp,hb,h⟩ := q
    refine ⟨p,ll (leP _ _) hp,fun j hj => bit_iff ?_⟩
    exact (h j hj).symm.trans ((cy _ (llt (window_mono _ hj) hb)).symm.trans
      (hm _ (ll (ll (leQ _ _) hp) (le_of_lt (window_late _ _)))))

end IU891
