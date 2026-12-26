import IU1772Counting
/-! Ordinal height, and exact tests for preserving internal cardinalities and cofinalities. The height hypothesis concerns the ground set alone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


def Height (M : ZFSet.{u}) := ∀ x ∈ M, ∃ r ∈ M, OrdinalSet r ∧ x.rank < r.rank

theorem ordinal_lt {x y : ZFSet.{u}} (hx : OrdinalSet x) (hy : OrdinalSet y)
    (lt : x.rank < y.rank) : x ∈ y := by
  obtain ⟨t,ht,le⟩ := lt_rank_iff.mp lt
  have ho := hy.sub ht
  have hty := rank_lt_of_mem ht
  rcases le.eq_or_lt with e|l
  · have eq : x = t := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        exact ordinal_lt (hx.sub hz) ho ((rank_lt_of_mem hz).trans_eq e)
      · intro hz
        exact ordinal_lt (ho.sub hz) hx ((rank_lt_of_mem hz).trans_eq e.symm)
    exact eq.symm ▸ ht
  · exact hy.1 t ht x (ordinal_lt hx ho l)
termination_by y.rank
decreasing_by all_goals assumption

variable {P} {G : Set P.Conditions}
theorem rank_get (P : InternalForcing M) (G : Set P.Conditions) (x : ZFSet.{u}) :
    (val P G x).rank ≤ x.rank := by
  apply rank_le_iff.mpr
  intro z hz
  obtain ⟨t,p,e,_,rfl⟩ := (mem_val P G x z).mp hz
  exact (rank_get P G t).trans_lt (child_rank e)
termination_by x.rank
decreasing_by exact child_rank e

theorem no_new_ordinals (h : Height M) {r : ZFSet.{u}} (hr : r ∈ extension P G)
    (ho : OrdinalSet r) : r ∈ M := by
  obtain ⟨x,hx,_,rfl⟩ := (mem_extension P G _).mp hr
  obtain ⟨s,hs,k,e⟩ := h x hx
  exact P.down hs (ordinal_lt ho k ((rank_get P G x).trans_lt e))

def Preserves (M N : ZFSet.{u}) :=
  (∀ r ∈ M, Initial M r ↔ Initial N r) ∧
  ∀ r ∈ M, OrdinalSet r → ∀ d ∈ M, Cof M r d → Cof N r d

def injCode {N : ZFSet.{u}} (U : Space N) :=
  (Test.ex (Test.inj U (arg N 0).up (arg N 1).up Slot.new)).code
def cofCode {N : ZFSet.{u}} (U : Space N) :=
  (Test.ex (Test.cof U (arg N 0).up (arg N 1).up Slot.new)).code

theorem inj_code {N : ZFSet.{u}} (U : Space M) (W : Space N) : injCode U = injCode W := rfl
theorem cof_code {N : ZFSet.{u}} (U : Space M) (W : Space N) : cofCode U = cofCode W := rfl

variable (B : GroundZF M)
def Hit (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (φ : Sentence) :=
  ∃ p ∈ G, Force P p (Code.args (Code.old B P hx) (Code.old B P hy)) φ

def Forbidden (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions) :=
  (∃ r, ∃ hr : r ∈ M, Initial M r ∧ ∃ d, ∃ hd : d ∈ r,
      Hit B P G hr (P.down hr hd) (injCode (ground_space P B))) ∨
  (∃ r, ∃ hr : r ∈ M, OrdinalSet r ∧ ∃ d, ∃ hd : d ∈ M, Cof M r d ∧
    ∃ t, ∃ ht : t ∈ d, Hit B P G (P.down hd ht) hr (cofCode (ground_space P B)))

variable (hG : Generic P G)
include hG

theorem hit_iff {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) (φ : Sentence) :
    Hit B P G hx hy φ ↔ Holds (extension P G) (push x (fun _ => y)) φ := by
  let a := Code.old B P hx
  let b := Code.old B P hy
  have e : (fun i => val P G (Code.args a b i)) = push x (fun _ => y) := by
    funext i
    cases i
    · exact Code.old_get B hx hG
    · exact Code.old_get B hy hG
  rw [← e]
  exact (forcing_truth B hG φ (Code.args_names a b)).symm

theorem hit_inj {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    Hit B P G hx hy (injCode (ground_space P B)) ↔ ∃ f ∈ extension P G, Injects x y f := by
  have down := ground_subset_extension P (B.basic.checkFragment P) hG
  have U := generic_space B hG
  rw [hit_iff B hG,inj_code _ U]
  exact (Test.ex (Test.inj U (arg _ 0).up (arg _ 1).up Slot.new)).sound
    _ (two (down hx) (down hy))

theorem hit_cof {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    Hit B P G hx hy (cofCode (ground_space P B)) ↔ ∃ f ∈ extension P G, Cofinal x y f := by
  have down := ground_subset_extension P (B.basic.checkFragment P) hG
  have U := generic_space B hG
  rw [hit_iff B hG,cof_code _ U]
  exact (Test.ex (Test.cof U (arg _ 0).up (arg _ 1).up Slot.new)).sound
    _ (two (down hx) (down hy))

theorem preservation_iff : Preserves M (extension P G) ↔ ¬ Forbidden B P G := by
  constructor
  · rintro ⟨card,cf⟩ (⟨r,hr,i,d,hd,bad⟩|⟨r,hr,o,d,hd,k,t,ht,bad⟩)
    · exact ((card r hr).mp i).2 d hd ((hit_inj B hG _ _).mp bad)
    · exact (cf r hr o d hd k).2.2 t ht ((hit_cof B hG _ _).mp bad)
  · intro ok
    refine ⟨fun r hr => ⟨fun i => ⟨i.1,?_⟩,ground_initial_of_initial P B hG⟩,?_⟩
    · intro d hd e
      exact ok (.inl ⟨r,hr,i,d,hd,(hit_inj B hG _ _).mpr e⟩)
    · intro r hr o d hd k
      obtain ⟨f,hf,c⟩ := k.2.1
      refine ⟨k.1,⟨f,ground_subset_extension P (B.basic.checkFragment P) hG hf,c⟩,?_⟩
      intro t ht e
      exact ok (.inr ⟨r,hr,o,d,hd,k,t,ht,(hit_cof B hG _ _).mpr e⟩)


omit hG
variable {N D L V S T E J : ZFSet.{u}}

theorem Preserves.next (h : Preserves M N) {r s : ZFSet.{u}}
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M) (hs : s ∈ M) :
    Next M r s ↔ Next N r s := by
  unfold Next
  refine and_congr_right fun _ => and_congr (h.1 _ hs) ?_
  exact forall_congr' fun t => forall_congr' fun ht =>
    not_congr (and_congr_right fun _ => h.1 t (down hs ht))

theorem Preserves.scale (h : Preserves M N) (W : Space M) (hl : L ∈ M)
    (v : Scale M D L V) : Scale N D L V := by
  have row := v.1
  refine ⟨⟨row.1,?_,row.2.2⟩,?_⟩
  · intro i hi r hr e
    obtain ⟨dr,ir,k⟩ := row.2.1 i hi r hr e
    have hm := W.down hl hr
    exact ⟨dr,(h.1 r hm).mp ir,h.2 r hm ir.1 r hm k⟩
  intro i hi r hr e
  have hm := W.down hl hr
  obtain ⟨before,lim⟩ := v.2 i hi r hr e
  constructor
  · intro j hj t ht f
    obtain ⟨s,hs,z,hz,k,m⟩ := before j hj t ht f
    exact ⟨s,hs,z,hz,(h.next W.down (W.down hm hs)).mp k,(h.next W.down (W.down hm hz)).mp m⟩
  intro hlim
  obtain ⟨b,hb,c,hc,ib,k,bound⟩ := lim hlim
  refine ⟨b,hb,c,hc,(h.1 b (W.down hm hb)).mp ib,(h.next W.down (W.down hm hc)).mp k,?_⟩
  intro j hj t ht f
  obtain ⟨s,hs,z,hz,q,m,e⟩ := bound j hj t ht f
  exact ⟨s,hs,z,hz,(h.next W.down (W.down hm hs)).mp q,(h.next W.down (W.down hm hz)).mp m,e⟩

theorem Preserves.jump (h : Preserves M N) (W : Space M) (inc : M ⊆ N)
    (hl : L ∈ M) (j : JumpRow M D L V T) : JumpRow N D L V T :=
  ⟨inc j.1,j.2.1,fun i hi r hr e t ht =>
    (j.2.2 i hi r hr e t ht).trans (h.next W.down (W.down hl ht))⟩

theorem Preserves.table (h : Preserves M N) (W : Space M) (inc : M ⊆ N)
    (hl : L ∈ M) (t : Table M D L V S T E J) : Table N D L V S T E J :=
  ⟨h.jump W inc hl t.tau,h.jump W inc hl t.eta,inc t.selected.1,t.selected.2⟩

include hG in
theorem target_iff (hd : D ∈ M) (hl : L ∈ M) (hv : V ∈ M)
    (scale : Scale M D L V) (t : Table M D L V S T E J) :
    (Preserves M (extension P G) ∧ Scale (extension P G) D L V ∧
      Table (extension P G) D L V S T E J ∧ Display (extension P G) D V J) ↔
    (¬ Forbidden B P G ∧ ∃ p ∈ G, Force P p
      (triple (Code.old B P hd) (Code.old B P hv) (Code.old B P t.selected.1))
      (displayCode (ground_space P B))) := by
  have k := forced_display B hG (Code.old B P hd) (Code.old B P hv) (Code.old B P t.selected.1)
  rw [Code.old_get B hd hG,Code.old_get B hv hG,Code.old_get B t.selected.1 hG] at k
  have m := ground_space P B
  have inc := ground_subset_extension P (B.basic.checkFragment P) hG
  exact ⟨fun e => ⟨(preservation_iff B hG).mp e.1,k.mp e.2.2.2⟩,fun e => by
    have h := (preservation_iff B hG).mpr e.1
    exact ⟨h,h.scale m hl scale,h.table m inc hl t,k.mpr e.2⟩⟩

end MixedBV.Ground.Relative
end
