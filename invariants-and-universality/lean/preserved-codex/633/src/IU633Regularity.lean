import IU633Sections
import IU633Union
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {X : M.obj}
set_option maxHeartbeats 2100000
set_option maxRecDepth 3500

def PSP (M : Model.{u}) := ∀ X, M.sub X (reals M) → ¬ (model M).count M.omega X →
  into M (reals M) X
def Avoid (M : Model.{u}) (P : M.obj → Prop) :=
  ∃ G, DenseCode M G ∧ ∀ x : Real M, passes G x → ¬ P x.v
theorem perfect (p : PSP M) : Perfect M := by
  intro U sub n
  let f z := code (view M z)
  have v : V (base M) f := codeDef (RV.view (V.root M))
  let X := cutSet M (reals M) (fun z => M.mem (f z) U)
  have m (x) : M.mem x X ↔ M.mem x (reals M) ∧ M.mem (f x) U :=
    cut_mem _ (v.mem (V.const U)) _
  have im : U = img M X f := by
    apply M.ext
    intro y; rw [img_mem _ v]
    constructor
    · intro hy
      obtain ⟨r,rfl⟩ := (codes_spec M _).mp (sub _ hy)
      have e : f r.v = code r := by unfold f; rw [view_eq]
      exact ⟨_,(m _).mpr ⟨(M.power_spec _ _).mpr r.sub,e.symm ▸ hy⟩,e.symm⟩
    · rintro ⟨x,hx,rfl⟩; exact ((m _).mp hx).2
  have e := p X (fun _ h => ((m _).mp h).1) (fun t => n (by rw [im]; exact count_image v t))
  have rv {z} (hz : M.mem z X) : (view M z).v = z :=
    congrArg Real.v (view_eq (M:=M) ⟨_,(M.power_spec _ _).mp ((m _).mp hz).1⟩)
  obtain ⟨g,eg,_⟩ := formEmb (X:=X) (Y:=U) v (fun _ t => ((m _).mp t).2)
    (fun _ _ hx hy eq => (rv hx).symm.trans ((congrArg Real.v (code_inj eq)).trans (rv hy)))
  exact compose e ⟨g,eg⟩

theorem miss (r : Real M) (w : N M) (hw : Bin w) :
    ∃ u, Bin u ∧ Pre w u ∧ ∃ i, i < lo u ∧ look u i ≠ bit r i := by
  let b : N M := if bit r (lo w) = 0 then 1 else 0
  have bo : b = 0 ∨ b = 1 := by unfold b; split; exact .inr rfl; exact .inl rfl
  have ne : b ≠ bit r (lo w) := by
    unfold b; split
    next t => rw [t]; exact nz
    next t => exact Ne.symm t
  let f i := if i < lo w then look w i else b
  have hf : Inside f := graph_exists (by unfold f; fw)
  refine ⟨tab (S (lo w)) f,?_,⟨by rw [lo_tab]; exact le_of_lt (next _),?_⟩,lo w,
    by rw [lo_tab]; exact next _,?_⟩
  · intro i hi
    rw [lo_tab] at hi; rw [look_tab hf hi]
    unfold f; split
    next l => exact hw i l
    · exact bo
  · intro i hi
    rw [look_tab hf (trans hi (next _))]; unfold f; rw [ite_eq_left hi]
  · rw [look_tab hf (next _)]; unfold f; rw [ite_eq_right (ir _)]; exact ne

theorem avoidCount (c : (model M).count M.omega X) : Avoid M (fun x => M.mem x X) := by
  obtain ⟨g,eg⟩ := c
  let r (n : N M) := view M (back M g n.v)
  let P (n w : N M) := ∃ i, i < lo w ∧ look w i ≠ bit (r n) i
  obtain ⟨G,h⟩ := sep (M:=M) M.omega
    (p:=fun z => P (lo (asN M z)) (hi (asN M z))) (by
      unfold P r
      apply D.exN; apply D.and; · fw
      apply D.notEq; apply Num.eq; · fw
      exact (RV.view (backDef g (Num.norm (V.root M).up).lo.v)).bit.call
        (Num.norm (V.last _)))
  have test (n w : N M) : Hit G n w ↔ P n w := by
    unfold Hit; rw [h,and_iff_right (cp n w).ok,asN_v,lo_cp,hi_cp]
  refine ⟨G,⟨fun _ u => ((h _).mp u).1,?_⟩,?_⟩
  · intro n w hw
    obtain ⟨u,hu,t,i,hi,ne⟩ := miss (r n) w hw
    exact ⟨u,hu,t,fun v _ l => (test _ _).mpr
      ⟨i,tll hi l.1,fun eq => ne ((l.2 _ hi).trans eq)⟩⟩
  · intro x hx t
    obtain ⟨a,ha,hg⟩ := eg.1.2.2 _ t
    let n : N M := ⟨a,ha⟩
    have e : r n = x := by change view M (back M g a) = x; rw [recover eg hg,view_eq]
    obtain ⟨k,u⟩ := hx n
    obtain ⟨i,hi,ne⟩ := (test _ _).mp u
    rw [lo_tab] at hi
    exact ne (by rw [look_tab (bitIn x) hi,e])

end IU633FO
