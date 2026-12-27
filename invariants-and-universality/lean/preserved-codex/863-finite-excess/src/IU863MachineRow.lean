import IU863MachineStep
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Search
open Machine
variable {P : N M → Prop} {p n x y i j : N M} {F : M.obj} {o t : Fn M}

def Exact (P : N M → Prop) (p : N M) (o : Fn M) :=
  ∀ x y, Read P p x y ↔ o x = y

theorem iter_word (s : N M → N M → N M) (d : Step s) (a x y : N M) :
    (∃ w, a = look w 0 ∧ y = look w x ∧ ∀ t, t < x → s t (look w t) = look w (S t)) ↔
      iter a s x = y := by
  constructor
  · rintro ⟨w,f,g,h⟩
    suffices ∀ j, j ≤ x → iter a s j = look w j from (this x (refl _)).trans g.symm
    intro j
    apply D.ind (r:=fun j => j ≤ x → iter a s j = look w j) _ _ _ j
    · apply D.imp; · fg
      exact (Num.iter (s:=fun _ => s) (Num.const a) (Num.norm (V.root _))
        (d (Num.norm (V.last _)).up (Num.norm (V.last _)))).eq
          ((Num.const _).look (Num.norm (V.root _)))
    · rw [iter_zero a d]; exact fun _ => f
    intro i ih e
    rw [iter_succ _ d,ih (le_of_lt (Sle.mp e)),h i (Sle.mp e)]
  intro v
  have u : Inside (iter a s) := graph_exists (Num.iter (s:=fun _ => s)
    (Num.const a) (Num.norm (V.root _)) (d (Num.norm (V.last _)).up (Num.norm (V.last _))))
  refine ⟨tab (S x) (iter a s),?_,?_,fun i hi => ?_⟩
  · rw [look_tab u (ltS.mpr (zle x)),iter_zero _ d]
  · rw [look_tab u (next _),v]
  rw [look_tab u (trans hi (next _)),look_tab u (ltS.mpr (Sle.mpr hi)),iter_succ _ d]

theorem minim_word {f : Fn M} (d : Inside f) (x y z : N M)
    (v : f (cp x z) = 0 ∧ ∀ i, i < z → f (cp x i) ≠ 0) :
    (∃ w, f (cp x y) = 0 ∧ ∀ i, i < y → f (cp x i) = look w i ∧ look w i ≠ 0) ↔
      z = y := by
  constructor
  · rintro ⟨_,h,g⟩
    exact Smallest.eq (P:=fun t => f (cp x t) = 0) v
      ⟨h,fun i e u => (g i e).2 ((g i e).1.symm.trans u)⟩
  rintro rfl
  have w : Inside (fun i => f (cp x i)) :=
    graph_exists ((FnV.fixed d).call ((Num.const _).cp (Num.norm (V.root _))))
  exact ⟨tab z (fun i => f (cp x i)),v.1,fun i h => by rw [look_tab w h]; exact ⟨rfl,v.2 _ h⟩⟩

theorem entryIn (M : Model.{u}) (F : M.obj) (j : N M) : Inside (Machine.entry M F j) :=
  graph_exists (by unfold Machine.entry; fg)

theorem row_succ_equiv {a b : N M} : S a = S b ↔ a = b :=
  ⟨injS,congrArg S⟩
theorem row_zero_not_succ (a : N M) : (0 : N M) ≠ S a := Ne.symm (sn a)
theorem row_one_eq : (1 : N M) = S 0 := rfl

theorem op_exact {r : N M} (a : Exact P (hi p) o)
    (d : Row o F n r t)
    (prev : ∀ i, i < n → ∀ x y, Raw P p i x y ↔ Machine.entry M F i x = y)
    (x y : N M) : (∃ w, Op P p x y w r) ↔ t x = y := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,w⟩⟩|
    ⟨j,l,hj,hl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨j,l,m,hj,hl,hm,rfl,rfl⟩ <;>
    simp only [Op,lo_cp,hi_cp,row_one_eq,row_succ_equiv,row_zero_not_succ,sn,true_and,false_and,or_false,false_or]
  · exact ⟨fun ⟨_,h⟩ => (a x y).mp h,fun h => ⟨0,(a x y).mpr h⟩⟩
  · exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨0,h.symm⟩⟩
  · exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨0,h.symm⟩⟩
  · simp only [prev j hj]; exact ⟨fun ⟨_,h,g⟩ => (congrArg S h).trans g.symm,fun h => ⟨_,rfl,h.symm⟩⟩
  · simp only [prev j hj]; exact ⟨fun ⟨_,h,g⟩ => (congrArg lo h).trans g.symm,fun h => ⟨_,rfl,h.symm⟩⟩
  · simp only [prev j hj]; exact ⟨fun ⟨_,h,g⟩ => (congrArg hi h).trans g.symm,fun h => ⟨_,rfl,h.symm⟩⟩
  · simp only [prev j hj]
    exact minim_word (entryIn _ _ _) _ _ _ (w x)
  · simp only [prev j hj,prev l hl]
    exact ⟨fun ⟨_,d,e⟩ => d.symm ▸ e,fun h => ⟨_,rfl,h⟩⟩
  · simp only [prev j hj,prev l hl]
    constructor
    · rintro ⟨w,g,h,b⟩; rw [g,h,b]
    intro u
    refine ⟨cp (Machine.entry M F j x) (Machine.entry M F l x),?_⟩
    simp only [lo_cp,hi_cp]; exact ⟨trivial,trivial,u.symm⟩
  · simp only [prev j hj,prev l hl]
    exact iter_word (fun i z => Machine.entry M F l (cp (lo x) (cp i z)))
      (fun i z => (FnV.fixed (entryIn _ _ _)).call ((Num.const _).cp (i.cp z))) _ _ _
  simp only [prev j hj,prev l hl,prev m hm]
  constructor
  · rintro ⟨w,h,v⟩
    rw [h]; rcases v with ⟨e,u⟩|⟨e,u⟩
    · rwa [ite_eq_left e]
    rwa [ite_eq_right e]
  intro h
  refine ⟨_,rfl,?_⟩
  split at h
  · exact .inl ⟨by assumption,h⟩
  exact .inr ⟨by assumption,h⟩

end Search

end IU863.Labels
end
