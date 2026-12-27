import InsertModel224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {A₀ Δ Z : M.obj}
variable {x x' y' w' g : M.obj}

theorem sufficient (ad : AD M) (z : ZeroOne M) (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U) (ha : IU222FO.Rows M I a)
    (hb : IU222FO.Rows M J b) 
    (fw : ∀ E, M.sub E (orbits M J H) →
      Typical M J (fun r => M.mem (IU224.sample M J H b r) E) →
        Outer M I G a T U f (fun o => M.mem o E)) :
    IU224.Exact M I G a e J H b d T U f := by
  apply (outer_exact ad z ci cj li lj u ha).mpr
  intro E hE
  refine ⟨fw E hE,fun h => ?_⟩
  rcases decide_orbit z cj hb H E with w|w
  · exact w
  obtain ⟨D,q⟩ := sep (orbits M J H) (p:=fun o => ¬M.mem o E) (by fo)
  obtain ⟨C,c,_,r⟩ := fw D (fun _ ht => ((q _).mp ht).1)
    (w.imp fun _ hr t => (q _).mpr ⟨sample_valid hb hr H,t⟩)
  obtain ⟨B,k,_,s⟩ := h
  exfalso
  apply u.proper
  apply IU224.combine u c k (fun _ ht => (M.empty_spec _ ht).elim)
  intro t ht ht'
  obtain ⟨_,_,a₁,a₂⟩ := realize (fair ad z) ci (typical_pair (r _ ht) (s _ ht'))
  exact (((q _).mp a₁).2 a₂).elim

def NewFull (M : Model.{u}) (J H b K E w : M.obj) :=
  Typical M K fun r => M.mem (IU224.orbit M J H (mix M J (diff M J K) b w r)) E

theorem slice_full (ad : AD M) (cj : CountableIn M J) (s : M.sub K J)
    (hb : IU222FO.Rows M J b) (h : Typical M J (fun r => M.mem (IU224.sample M J H b r) E)) :
    Typical M (diff M J K) (fun w => NewFull M J H b K E (draw M (diff M J K) b w)) := by
  let L := diff M J K
  have c : IU222FO.Complement M J L K := by
    intro j; rw [show L = _ from rfl,diff_spec]
    exact ⟨fun a => ⟨s _ a,fun n => n.2 a⟩,fun e => byContradiction fun n => e.2 ⟨e.1,n⟩⟩
  have y := (section_iff (sections_of_ad M ad) cj (mask_sub J K) c
    (P:=fun r => M.mem (IU224.sample M J H b r) E)
    ((IU224.orbitV _ _ (IU224.drawV _ _ (V.root _))).mem (V.const _))).mp h
  apply y.imp
  intro w _ g
  apply g.imp
  intro r _ t
  rw [IU224.sample,sameDraw hb (spliced _ _ _ _ _)] at t
  rwa [mix_draw]

theorem old_integrate (ad : AD M) (cj : CountableIn M J) (s : M.sub K J)
    (act : Action M J H) (hb : IU222FO.Rows M J b)
    (h : Typical M J (fun r => M.mem (IU224.sample M J H b r) E))
    (ex : IU224.push M T (orbits M (diff M J K) (induced M J H (diff M J K))) g U =
      law M (diff M J K) (induced M J H (diff M J K)) (IU224.restrict M (diff M J K) b)) :
    ∃ C, M.mem C U ∧ M.sub C T ∧ ∀ t, M.mem t C →
      ∃ w, M.mem w (read M g t) ∧ NewFull M J H b K E w := by
  let L := diff M J K
  let Q := induced M J H L
  let P := fun o => ∃ w, M.mem w o ∧ NewFull M J H b K E w
  have dp : D (base M) P := by
    unfold P NewFull
    repeat' first | with_reducible apply d_mix | with_reducible apply IU224.orbitV | fc1
  obtain ⟨B,t⟩ := sep (orbits M L Q) dp
  have hB : M.sub B (orbits M L Q) := fun _ e => ((t _).mp e).1
  have v : M.mem B (law M L Q (IU224.restrict M L b)) := by
    refine (law_mem _ _ _ _).mpr ⟨hB,(slice_full ad cj s hb h).imp ?_⟩
    intro r hr u
    rw [IU224.sample,subdraw (mask_sub _ _) hb hr]
    have ho := (IU224.orbits_mem L Q _).mpr
      ⟨_,degMap.mp (draw_degrees M L b r),rfl⟩
    exact (t _).mpr ⟨ho,_,(IU224.rep_iff (induced_action act (mask_sub _ _)) ho _).mpr
      ⟨degMap.mp (draw_degrees _ _ _ _),rfl⟩,u⟩
  rw [← ex,IU224.push_mem] at v
  exact ⟨_,v.2,fun _ a => ((IU224.inv_mem _ _ _ _).mp a).1,fun _ a =>
    ((t _).mp ((IU224.inv_mem _ _ _ _).mp a).2).2⟩

end Joined224
