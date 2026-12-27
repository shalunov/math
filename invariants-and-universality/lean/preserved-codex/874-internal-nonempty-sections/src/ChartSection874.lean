import ChartClosed874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU.SmallTests.DMeasure
include z

theorem fine_diffuse (hc : maps B.toSets B.omega B.two C) (hm : IU.SmallTests.Probability μ C B.omega)
    (fine : Fine μ C B.omega) : NoPointMass μ C C B.omega := by
  intro x t hx ht
  have Z := sm_zf z
  have hw := sm_omega z
  have s := sm_cantor z hc
  have j := closed_borel Z hw s (singleton_closed Z hw s hx ht)
  apply IU.SmallTests.null_of_budgets Z hw hm j
  intro d hd _ o ho h
  obtain ⟨n,hn,b⟩ := fine _ hd
  obtain ⟨u,hu,r⟩ := s
  obtain ⟨w,g,q⟩ := IU.SmallTests.BM.restrict_script Z ((r x).mp hx) (hw.closed Z hn)
  obtain ⟨v,p⟩ := Z.cylinder C w
  have j' := IU.SmallTests.Cylinder.borel Z (closed_borel Z hw (sm_cantor z hc)
    (space_closed z C)) ⟨_,_,hu,hn,g⟩ p
  refine b w v ⟨_,_,hu,hn,g⟩ g.1 p o ho (IU.SmallTests.Probability.mono Z hw hm j j' ?_ h)
  intro y hy
  obtain rfl := (ht y).mp hy
  exact (p _).mpr ⟨hx,q⟩

theorem positive_unit (hc : maps B.toSets B.omega B.two C) (hm : IU.SmallTests.Probability μ C B.omega)
    (ck : Closed K C B.omega) (pos : ¬ IU.SmallTests.NullBorel μ K C B.omega) :
    ∃ d, B.mem d B.omega ∧ (∃ j, B.mem j d) ∧ IU.SmallTests.PositiveAt μ K B.one d := by
  apply Classical.byContradiction
  intro no
  apply pos
  apply IU.SmallTests.null_of_budgets (sm_zf z) (sm_omega z) hm
    (closed_borel (sm_zf z) (sm_omega z) (sm_cantor z hc) ck)
  rintro d m p o ⟨u,g,h⟩ a
  obtain rfl := z.empty_ext g
  have eq := B.ext o B.one (fun t => (h t).trans (z.succ_mem t _).symm)
  exact no ⟨d,m,p,eq ▸ a⟩

theorem closed_section (ad : IU874.AD B.toSets) (r : Rows B I e k)
    (hc : maps B.toSets B.omega B.two C) (hz : maps B.toSets I C Z)
    (hm : IU.SmallTests.Probability μ C B.omega) (fine : Fine μ C B.omega)
    (q : ∀ w, B.mem w F ↔ B.mem w Z ∧ ¬ B.mem w E) :
    ∃ K U d, Closed K C B.omega ∧ B.mem d B.omega ∧ (∃ j, B.mem j d) ∧
      IU.SmallTests.PositiveAt μ K B.one d ∧ OpenEvent B.toSets C I U ∧
      (∀ x, B.mem x U ↔ B.mem x Z ∧ ¬ B.mem (gather k I e B.omega B.omega x) K) ∧
      ((∀ x, B.mem x Z → ¬ B.mem x U → B.mem x E) ∨
       (∀ x, B.mem x Z → ¬ B.mem x U → B.mem x F)) := by
  obtain ⟨A,h⟩ := sep C ((dspread k I e B.omega (V.root B)).mem (V.const E))
  obtain ⟨K,ck,s,t,v⟩ := IU892Transfer.positive_monochromatic (sm_zf z) (sm_omega z)
    (sm_ad z ad) (sm_cantor z hc) hm (space_closed z _) (space_positive z hm)
    (fine_diffuse z hc hm fine) fine A
  obtain ⟨U,u,b⟩ := closed_rows z r hc hz ck
  obtain ⟨d,md,w,a⟩ := positive_unit z hc hm ck v
  refine ⟨K,U,d,ck,md,w,a,u,b,?_⟩
  have hK (x) (m : B.mem x Z) (f : ¬ B.mem x U) : B.mem (gather k I e B.omega B.omega x) K :=
    Classical.byContradiction (fun j => f ((b _).mpr ⟨m,j⟩))
  have j (x) (m : B.mem x Z) (f : ¬ B.mem x U) :
      B.mem (gather k I e B.omega B.omega x) A ↔ B.mem x E := by
    rw [h,spread_gather z r (allBlocks _) hc ((hz _).mp m)]
    exact ⟨And.right, fun u => ⟨s _ (hK _ m f),u⟩⟩
  rcases t with p|p
  · exact .inl (fun x m f => (j x m f).mp (p _ (hK _ m f)))
  · exact .inr (fun x m f => (q _).mpr ⟨m,fun g => p _ (hK _ m f) ((j x m f).mpr g)⟩)

#print axioms fine_diffuse
#print axioms positive_unit
#print axioms closed_section
end IU874.Link
