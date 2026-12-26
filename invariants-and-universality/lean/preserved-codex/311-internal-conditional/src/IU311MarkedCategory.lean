import IU311MarkedHit
import J821Choice

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

variable {d u c f : M.obj}

theorem prediction_matrix (R : M.obj → M.obj → Prop)
    (dr : D (base M).up (fun t => R t.1 t.2)) :
    ∃ T, ∀ i : N M, ∀ x, ArrayOn M d x → (M.atPair T i.v x ↔ R i.v x) := by
  have dr' : D (base M).up.up (fun a => R a.1.2 a.2) := by
    apply D.pull (B:=(base M).up.up) (r:=fun a => (a.1.2,a.2)) dr
    intro t h
    rcases h with rfl | ⟨a,ha,rfl⟩
    · exact .inl rfl
    rcases ha with rfl | ⟨p,rfl⟩
    · exact .inr ⟨Prod.snd,.inl rfl,rfl⟩
    · exact (base M).up.up.param p
  have dt : D (base M) (fun z => ∃ i x, z = M.ordered i x ∧ R i x) := by
    apply D.ex
    apply D.ex
    apply D.and _ dr'
    obj311
  obtain ⟨T,hT⟩ := sep (PairBound M M.omega (Boards M d)) dt
  refine ⟨T,fun i x hx => ?_⟩
  change M.mem (M.ordered i.v x) T ↔ R i.v x
  rw [hT]
  constructor
  · rintro ⟨_,j,z,hz,hr⟩
    obtain ⟨rfl,rfl⟩ := op_inj hz
    exact hr
  · intro hr
    exact ⟨pair_mem i.ok ((mem_boards _ _).mpr hx),i.v,x,rfl,hr⟩

theorem denseDef {Γ : Type u} {A : Ctx M Γ} {b : Γ → Real M} (h : RV A b) :
    D A (fun a => IU821FO.Dense (b a)) := by
  unfold IU821FO.Dense IU821FO.OpenAt IU821FO.Mark
  jl
  exact h.up.up.up.up

theorem allOpenDef {Γ : Type u} {A : Ctx M Γ} {b a : Γ → Real M}
    (hr : RV A b) (hx : RV A a) : D A (fun s => IU821FO.AllOpen (b s) (a s)) := by
  unfold IU821FO.AllOpen IU821FO.OpenAt IU821FO.Mark
  jl
  all_goals first | exact hr.up.up | exact hx.up.up

def GoodFor (M : Model.{u}) (d u c T : M.obj) (i : N M) (B : Real M) :=
  IU821FO.Dense B ∧ ∀ x, Fits M d u x → IU821FO.AllOpen B (view M (read M c x)) → M.atPair T i.v x

theorem goodForDef (T : M.obj) : IU821FO.ChoiceDef M (GoodFor M d u c T) := by
  intro Γ A i b hi hb
  unfold GoodFor
  apply D.and (denseDef hb)
  apply D.all
  apply D.imp (dFits (V.const _) (V.const _) (V.last A))
  apply D.imp (allOpenDef hb.up (RV.view (by obj311)))
  exact ((show V A.up (fun a => (i a.1).v) from hi.up).ord (V.last A)).mem (V.const T)

theorem contain_all_banks (S : M.obj) :
    ∃ B : Real M,
      (∀ i : N M, IU821FO.Dense (IU821FO.entry M S i)) →
        IU821FO.Dense B ∧ ∀ a, IU821FO.AllOpen B a → ∀ i, IU821FO.AllOpen (IU821FO.entry M S i) a := by
  let P (n w : N M) := IU821FO.Mark (IU821FO.entry M S (lo n)) (hi n) w
  have spec : D (base M) (fun a => P (lo (asN M a)) (hi (asN M a))) := by
    unfold P IU821FO.Mark
    have num := Num.norm (V.root M)
    exact (num.lo.hi.cp num.hi).mem (IU821FO.entryD (V.const S) num.lo.lo)
  obtain ⟨B,k⟩ := IU821FO.mark_set P spec
  refine ⟨B,fun h => ⟨?_,?_⟩⟩
  · intro n w
    obtain ⟨a,aw,t,tt,at'⟩ := h (lo n) (hi n) w
    exact ⟨a,aw,t,(k n t).mpr tt,at'⟩
  · intro a ha i j
    obtain ⟨w,kw,aw⟩ := ha (cp i j)
    have hh := (k _ _).mp kw
    simp only [P,lo_cp,hi_cp] at hh
    exact ⟨w,hh,aw⟩

theorem chart_omegaMeet_of_AD (ad : AD M) (hc : Chart M d u c) :
    OmegaMeet M d u := by
  intro R dr hR
  obtain ⟨T,exactT⟩ := prediction_matrix (d:=d) R dr
  have hex (i : N M) : ∃ B : Real M, GoodFor M d u c T i B := by
    obtain ⟨G,gG,res⟩ := hR i
    obtain ⟨B,bD,hb⟩ := chart_test_bank hc gG
    exact ⟨B,bD,fun x hx ha => (exactT i x hx.1).mpr (res x hx (hb x hx ha))⟩
  obtain ⟨S,fit⟩ := IU821FO.real_choice ad (goodForDef T) hex
  obtain ⟨B,hB⟩ := contain_all_banks S
  obtain ⟨den,all⟩ := hB (fun i => (fit i).1)
  exact (chart_generic hc den).mono fun x hx h i =>
    (exactT i x hx.1).mp ((fit i).2 x hx (all _ h i))

theorem marked_omegaMeet_of_AD (ad : AD M) (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) : OmegaMeet M d u := by
  by_cases ex : ∃ i, Free M d u i
  · obtain ⟨i,hi⟩ := ex
    obtain ⟨_,h⟩ := indices hi fi toN
    obtain ⟨_,hc⟩ := chart_exists h hm
    exact chart_omegaMeet_of_AD ad hc
  · obtain ⟨x,hx,unique⟩ := only_marked_board hm ex
    intro R _ rr
    apply plain
    intro y hy i
    obtain ⟨V,hV,v⟩ := rr i
    have all (j : N M) : M.mem x (read M V j.v) := by
      obtain ⟨z,hz,_,h⟩ := (hV.2 j).2 x hx M.empty (small_empty M) (empty_sub _) 0
      exact (unique z hz).symm ▸ h
    exact unique y hy ▸ v x hx all

/-- Actual native marked-board category rules under internal AD. The
only geometric data are the mark and actual internal slot enumeration. -/
theorem marked_category_of_AD (ad : AD M) (hm : Mark M d u) (fi : Injects M d f)
    (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) : CategoryRules M d u :=
  ⟨marked_base hm fi toN,fun _ p _ _ => marked_hit hm fi toN p,
    marked_omegaMeet_of_AD ad hm fi toN⟩

theorem Streams.of_AD {layout : M.obj} (ad : AD M)
    (number : ∃ t, On M d t ∧ Injects M d t ∧ ∀ i, M.mem i d → M.mem (read M t i) M.omega)
    (rich : Rich M d layout) : Streams M d layout := by
  apply Streams.of_regular_AD ad number rich
  intro u hu
  obtain ⟨_,_,hf,ht⟩ := number
  exact marked_category_of_AD ad hu hf ht

end IU311Internal

#print axioms IU311Internal.marked_omegaMeet_of_AD
#print axioms IU311Internal.marked_category_of_AD
#print axioms IU311Internal.Streams.of_AD
