import IU311MarkedBase
import IU311InternalBaireFusion

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

variable {d u c f : M.obj}

def SafeWord (M : Model.{u}) (d u c U : M.obj) (w : N M) :=
  ∀ y, Fits M d u y → IU821FO.InCyl (view M (read M c y)) w → M.mem y U

theorem dSafeWord {Γ : Type u} {A : Ctx M Γ} {U : Γ → M.obj} {w : Γ → N M}
    (hU : V A U) (hw : Num A w) :
    D A (fun s => SafeWord M d u c (U s) (w s)) := by
  unfold SafeWord
  apply D.all
  apply D.imp (dFits (V.const _) (V.const _) (V.last A))
  apply D.imp _ ((V.last A).mem hU.up)
  apply IU821FO.inCylD (RV.view _) hw.up
  obj311

theorem chartSafe_refine (hc : Chart M d u c) {U : M.obj}
    (ho : OpenRel M d u U) (hd : DenseRel M d u U) (w : N M) :
    ∃ a : Real M, IU821FO.InCyl a w ∧ ∃ v, SafeWord M d u c U v ∧ IU821FO.InCyl a v := by
  obtain ⟨b,hb⟩ := IU821FO.realize w
  obtain ⟨x,hx,ex⟩ := hc.onto b
  obtain ⟨s,hs,hsub,n,inside⟩ := hc.cont x hx w (by rwa [ex,view_eq])
  obtain ⟨y,hy,cy,uy⟩ := hd x hx s hs hsub n
  have wy : IU821FO.InCyl (view M (read M c y)) w := inside y hy cy
  let W := cut M (Boards M d) (fun z => M.mem z U ∧ IU821FO.InCyl (view M (read M c z)) w)
  have dd : D (base M) (fun z => M.mem z U ∧ IU821FO.InCyl (view M (read M c z)) w) := by
    apply D.and ((V.root M).mem (V.const _))
    apply IU821FO.inCylD (RV.view _) (Num.const _)
    obj311
  have Viff (z : M.obj) (hz : Fits M d u z) :
      M.mem z W ↔ M.mem z U ∧ IU821FO.InCyl (view M (read M c z)) w :=
    (mem_cut _ dd z).trans (and_iff_right ((mem_boards _ _).mpr hz.1))
  have op : OpenRel M d u W := by
    intro z hz zV
    obtain ⟨zU,zw⟩ := (Viff z hz).mp zV
    obtain ⟨p,hp,ps,i,inside₁⟩ := ho z hz zU
    obtain ⟨q,hq,qs,j,inside₂⟩ := hc.cont z hz w zw
    refine ⟨plusSet M p q,hp.union hq,?_,plus i j,?_⟩
    · intro k hk
      exact ((plus_mem _ _ _ _).mp hk).elim (ps k) (qs k)
    · intro t ht H
      refine (Viff t ht).mpr ⟨inside₁ t ht ?_,inside₂ t ht ?_⟩
      · exact fun k hk l hl => H k ((plus_mem _ _ _ _).mpr (.inl hk)) l (tll hl (leP _ _))
      · exact fun k hk l hl => H k ((plus_mem _ _ _ _).mpr (.inr hk)) l (tll hl (leQ _ _))
  have hv : Patch M d u W := ⟨op,y,hy,(Viff y hy).mpr ⟨uy,wy⟩⟩
  obtain ⟨v,vs⟩ := chart_refines_patch hc hv
  obtain ⟨a,av⟩ := IU821FO.realize v
  obtain ⟨t,ht,et⟩ := hc.onto a
  have vt : IU821FO.InCyl (view M (read M c t)) v := by rwa [et,view_eq]
  have aw := ((Viff t ht).mp (vs t ht vt)).2
  rw [et,view_eq] at aw
  exact ⟨a,aw,v,fun z hz zv => ((Viff z hz).mp (vs z hz zv)).1,av⟩

theorem chart_test_bank (hc : Chart M d u c) {G : M.obj} (t : Tests M d u G) :
    ∃ B : Real M, IU821FO.Dense B ∧
      ∀ x, Fits M d u x → IU821FO.AllOpen B (view M (read M c x)) → Pass M G x := by
  obtain ⟨B,spec⟩ := IU821FO.mark_set (fun j w => SafeWord M d u c (read M G j.v) w)
    (by
      apply dSafeWord _ ((Num.norm (V.root M)).hi)
      obj311)
  refine ⟨B,fun j w => ?_,fun x hx hp j => ?_⟩
  · obtain ⟨a,aw,v,sv,av⟩ := chartSafe_refine hc (t.2 j).1 (t.2 j).2 w
    exact ⟨a,aw,v,(spec j v).mpr sv,av⟩
  · obtain ⟨v,mv,av⟩ := hp j
    exact (spec j v).mp mv x hx av

theorem joint_open_banks {B C : Real M} (hB : IU821FO.Dense B) (hC : IU821FO.Dense C) :
    ∃ S : Real M, IU821FO.Dense S ∧
      ∀ a, IU821FO.AllOpen S a → IU821FO.AllOpen B a ∧ IU821FO.AllOpen C a := by
  let P (j w : N M) :=
    (hi j = 0 ∧ IU821FO.Mark B (lo j) w) ∨
      (hi j ≠ 0 ∧ IU821FO.Mark C (lo j) w)
  have hP : D (base M) (fun a => P (lo (asN M a)) (hi (asN M a))) := by
    unfold P IU821FO.Mark
    jl
  obtain ⟨S,hS⟩ := IU821FO.mark_set P hP
  refine ⟨S,fun j w => ?_,fun a ha => ⟨?_,?_⟩⟩
  · by_cases e : hi j = 0
    · obtain ⟨b,bw,v,hv,bv⟩ := hB (lo j) w
      exact ⟨b,bw,v,(hS j v).mpr (.inl ⟨e,hv⟩),bv⟩
    · obtain ⟨b,bw,v,hv,bv⟩ := hC (lo j) w
      exact ⟨b,bw,v,(hS j v).mpr (.inr ⟨e,hv⟩),bv⟩
  · intro j
    obtain ⟨v,mv,hv⟩ := ha (cp j 0)
    have hh := (hS _ _).mp mv
    simp only [P,hi_cp,lo_cp] at hh
    exact ⟨v,hh.elim And.right (fun h => (h.1 rfl).elim),hv⟩
  · intro j
    obtain ⟨v,mv,hv⟩ := ha (cp j 1)
    have hh := (hS _ _).mp mv
    have one : (1 : N M) ≠ 0 := sn 0
    simp only [P,hi_cp,lo_cp] at hh
    exact ⟨v,hh.elim (fun h => (one h.1).elim) And.right,hv⟩

theorem chart_hit (hc : Chart M d u c) {U G H : M.obj}
    (hU : Patch M d u U) (hG : Tests M d u G) (hH : Tests M d u H) :
    ∃ x, Fits M d u x ∧ M.mem x U ∧ Pass M G x ∧ Pass M H x := by
  obtain ⟨w,wu⟩ := chart_refines_patch hc hU
  obtain ⟨B,bD,b⟩ := chart_test_bank hc hG
  obtain ⟨C,cD,k⟩ := chart_test_bank hc hH
  obtain ⟨S,sD,hs⟩ := joint_open_banks bD cD
  obtain ⟨a,aw,ad⟩ := dense_meets_word sD w
  obtain ⟨x,hx,eq⟩ := hc.onto a
  have xe : view M (read M c x) = a := by rw [eq,view_eq]
  exact ⟨x,hx,wu x hx (xe.symm ▸ aw),b x hx (xe.symm ▸ (hs a ad).1),
    k x hx (xe.symm ▸ (hs a ad).2)⟩

theorem marked_hit (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    {U G H : M.obj} (hU : Patch M d u U) (hG : Tests M d u G) (hH : Tests M d u H) :
    ∃ x, Fits M d u x ∧ M.mem x U ∧ Pass M G x ∧ Pass M H x := by
  by_cases ex : ∃ i, Free M d u i
  · obtain ⟨i,hi⟩ := ex
    obtain ⟨_,h⟩ := indices hi fi toN
    obtain ⟨_,hc⟩ := chart_exists h hm
    exact chart_hit hc hU hG hH
  · obtain ⟨x,hx,unique⟩ := only_marked_board hm ex
    obtain ⟨y,hy,uy⟩ := hU.2
    have meets {V : M.obj} (h : Tests M d u V) (j : N M) : M.mem x (read M V j.v) := by
      obtain ⟨z,hz,_,e⟩ := (h.2 j).2 x hx M.empty (small_empty M) (empty_sub _) 0
      exact (unique z hz).symm ▸ e
    exact ⟨x,hx,(unique y hy).symm ▸ uy,meets hG,meets hH⟩

end IU311Internal

#print axioms IU311Internal.marked_hit
