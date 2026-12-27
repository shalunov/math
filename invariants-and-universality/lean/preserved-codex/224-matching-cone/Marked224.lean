import Separate224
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
variable {i j k : M.obj} {x : Real M}

open IU224 (orbits Layout Action Preserves UF Witness)
def Marked (M : Model.{u}) (I a J b r y : M.obj) :=
  Separated M I a J b r y ∧
  ∀ j, M.mem j J → Head M I (mark M I a r y j) ∧
    ∀ i, M.mem i (mark M I a r y j) ↔ M.mem i I ∧
      IU224.leD M (read M (IU224.draw M I a r) i) (read M y j)

theorem marked_output (ad : AD M) (z : ZeroOne M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (act : Action M J H) (p : Preserves M J H b) (fin : FiniteOrbits M J H)
    (hf : M.mem f (Witness M I G J H T)) (ex : IU224.Exact M I G a e J H b d T U f) :
    ∃ C, M.mem C U ∧ M.sub C T ∧ ∀ t, M.mem t C →
      ∃ O, (∀ j, M.mem j J → FiniteIn M (read M O j)) ∧ Typical M I (fun r =>
        ∀ y, M.mem y (IU224.out M I G a f t r) → Marked M I a J b r y ∧
        ∀ j, M.mem j J → mark M I a r y j = M.empty → M.mem (read M y j) (read M O j)) := by
  obtain ⟨E,hE⟩ := sep (IU224.space M J (IU224.degrees M)) (localD (M:=M) I a J b)
  have full := (regular_target (fair ad z) ci cj a b).imp
    (P:=fun r => M.mem (draw M J b r) E) (fun _ _ l =>
      (hE _).mpr ⟨(IU224.maps_iff _ _ _).mpr (degMap.mp (draw_degrees _ _ _ _)),l⟩)
  obtain ⟨C,c,s,k⟩ := outer_lift ad z ci cj li lj act ha hb p u hf ex (fun _ h => h) full
  refine ⟨C,c,s,fun t ht => ?_⟩
  obtain ⟨O,l,w⟩ := supports decomp ci cj ha act fin hf (s _ ht)
  refine ⟨O,l,(typical_pair (k _ ht) (typical_pair (regular_source ad ci cj a b) w)).imp ?_⟩
  rintro r hr ⟨local₀,av,g⟩ y hy
  have ho := out_valid ha hf (s _ ht) hr
  have dy := ((IU224.rep_iff act ho _).mp hy).1
  have eq : IU224.restrict M J y = y :=
    IU224.map_eq (IU224.rest_maps (fun _ h => h) dy) dy (fun _ h => rest_read _ h)
  have v := local₀ _ hy
  rw [eq] at v
  exact ⟨⟨separate ((hE _).mp v).2 av,fun j hj =>
    (g j hj _).1 ((label hj ho).mpr ⟨y,hy,rfl⟩)⟩,fun j hj a =>
      (g j hj _).2.mpr ⟨⟨y,hy,rfl⟩,a⟩⟩

end Joined224
