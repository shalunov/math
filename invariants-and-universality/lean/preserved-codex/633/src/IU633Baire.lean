import IU633Category
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {G Q : M.obj}
set_option maxHeartbeats 2100000
set_option maxRecDepth 3500

def Begins (w : N M) (x : Real M) := ∀ i, i < lo w → bit x i = look w i

theorem binTab (x : Real M) (k : N M) : Bin (tab k (bit x)) := by
  intro i hi
  rw [lo_tab] at hi
  rw [look_tab (bitIn x) hi]; unfold bit
  split
  · exact .inr rfl
  · exact .inl rfl

theorem overwrite {w : N M} (h : Bin w) (x : Real M) :
    ∃ y, Begins w y ∧ ∀ i, lo w ≤ i → bit y i = bit x i := by
  let f i := if i < lo w then look w i else bit x i
  have hf : Inside f := graph_exists (by
    unfold f; apply Num.cond
    · fw
    · fw
    · exact (FnV.fixed (bitIn x)).call (Num.norm (V.root M)))
  refine ⟨tape f,fun i hi => ?_,fun i l => ?_⟩
  · rw [hf.bit_tape]; unfold f; rw [ite_eq_left hi]
    rcases h i hi with t|t <;> rw [t] <;> simp
  · rw [hf.bit_tape]; unfold f; rw [ite_eq_right (nlt l),bit_bool]

theorem goodDense (d : DenseCode M G) (n k v : N M) (hv : Bin v) :
    ∃ u, Bin u ∧ Pre v u ∧ ∀ z, Bin z → Pre u z → Good G n k z := by
  obtain ⟨x,hx,_⟩ := overwrite hv (zero M)
  let m := cp k (lo v)
  have pv : Pre v (tab m (bit x)) := by
    refine ⟨by rw [lo_tab]; exact cpR _ _,fun i hi => ?_⟩
    rw [look_tab (bitIn x) (tll hi (cpR k _)),hx i hi]
  obtain ⟨u,a,b⟩ := uniform d n k _ (binTab x m) (by rw [lo_tab]; exact cpL _ _)
  let f i := if i < k then bit x i else look u i
  have hf : Inside f := graph_exists (by
    unfold f; apply Num.cond
    · fw
    · exact (FnV.fixed (bitIn x)).call (Num.norm (V.root _))
    · fw)
  have bu : Bin (tab (lo u) f) := by
    intro i hi
    rw [lo_tab] at hi
    rw [look_tab hf hi]; unfold f; split
    · unfold bit; split
      · exact .inr rfl
      · exact .inl rfl
    · exact b.1 _ hi
  refine ⟨_,bu,⟨by rw [lo_tab]; exact ll pv.1 a.1,?_⟩,?_⟩
  · intro i hi
    rw [look_tab hf (tll hi (ll pv.1 a.1))]
    unfold f; split
    · exact (hx _ hi).symm
    next e => exact (pv.2 i hi).trans (a.2 i ((total _ _).resolve_right e) (tll hi pv.1))
  · intro z hz l
    refine ⟨hz,fun q hq e => b.2 _ hq (over ?_ e)⟩
    have g : Tail k u (tab (lo u) f) := by
      refine ⟨by rw [lo_tab]; exact refl _, fun i hi hi' => ?_⟩
      rw [look_tab hf hi']; unfold f; rw [ite_eq_right (nlt hi)]
    exact over g ⟨l.1,fun i _ => l.2 i⟩

theorem saturated (d : DenseCode M G) :
    ∃ H, DenseCode M H ∧ ∀ x : Real M, passes H x → ∀ y, E0 x y → passes G y := by
  obtain ⟨H,hH⟩ := sep M.omega (M:=M) (p:=fun a =>
    Good G (lo (lo (asN M a))) (hi (lo (asN M a))) (hi (asN M a))) (by
      unfold Good Bin Tail Hit; fw)
  have t (n u : N M) : Hit H n u ↔ Good G (lo n) (hi n) u := by
    unfold Hit; rw [hH,and_iff_right (cp n u).ok,asN_v,lo_cp,hi_cp]
  refine ⟨H,⟨fun _ hx => ((hH _).mp hx).1,?_⟩,?_⟩
  · intro n v hv
    obtain ⟨u,h,l,r⟩ := goodDense d (lo n) (hi n) v hv
    exact ⟨u,h,l,fun z hz p => (t _ _).mpr (r z hz p)⟩
  · rintro x hx y ⟨m,e⟩ n
    obtain ⟨k,v⟩ := hx (cp n m)
    have f := (t _ _).mp v
    rw [lo_cp,hi_cp] at f
    refine ⟨k,f.2 _ (binTab y k) ⟨by rw [lo_tab,lo_tab]; exact refl _,?_⟩⟩
    intro i l u
    rw [lo_tab] at u
    rw [look_tab (bitIn x) u,look_tab (bitIn y) u,e _ l]
end IU633FO
