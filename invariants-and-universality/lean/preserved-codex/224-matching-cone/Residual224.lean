import Constant224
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

variable {g : M.obj}
theorem subdraw (sub : M.sub L J) (hb : IU222FO.Rows M J b) (hr : IU222FO.Rows M L r) :
    IU224.draw M L (IU224.restrict M L b) r = draw M L b r := by
  rw [sameDraw (raw.mpr (IU224.rest_maps sub (raw.mp hb))) hr]
  apply array_eq (drawn _ _ _ _) (drawn _ _ _ _)
  intro i hi
  unfold X IU222FO.row
  rw [rest_read _ hi]

theorem residual (ad : AD M) (z : ZeroOne M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (act : Action M J H) (p₀ : Preserves M J H b)
    (hf : M.mem f (Witness M I G J H T)) (ex : IU224.Exact M I G a e J H b d T U f)
    (c : M.mem C U)
    (o₀ : ∀ t, M.mem t C → Typical M I (OldAt M I G a f J H p t (read M g t))) :
    let L := Unmarked M J p
    let Q := induced M J H L
    IU224.push M T (orbits M L Q) g U = law M L Q (IU224.restrict M L b) := by
  let L := Unmarked M J p
  let Q := induced M J H L
  have sub : M.sub L J := old_sub _
  have hL := raw.mpr (IU224.rest_maps sub (raw.mp hb))
  apply M.ext
  intro E
  rw [IU224.push_mem,law_mem]
  apply and_congr_right
  intro _
  let P := fun r => M.mem (IU224.sample M L Q (IU224.restrict M L b) r) E
  let B := IU224.inverse M T g E
  have v (t) : M.mem t B ↔ M.mem t T ∧ M.mem (read M g t) E := IU224.inv_mem _ _ _ _
  have l (R : M.obj → Prop) (dR : D (base M) R)
      (h : Typical M L (fun r => R (draw M L b r))) :
      ∃ D, M.mem D U ∧ ∀ t, M.mem t D → M.mem t C →
        ∃ y, oldOrbit M J H L y = read M g t ∧ R (IU224.restrict M L y) := by
    obtain ⟨A,k⟩ := sep (IU224.space M L (IU224.degrees M)) dR
    have w := h.imp (P:=fun r => M.mem (draw M L b r) A) (fun r _ a =>
      (k _).mpr ⟨(IU224.maps_iff _ _ _).mpr (degMap.mp (draw_degrees _ _ _ _)),a⟩)
    obtain ⟨D,hD,_,s⟩ := outer_lift ad z ci cj li lj act ha hb p₀ u hf ex sub w
    refine ⟨D,hD,fun t ht ht' => ?_⟩
    obtain ⟨_,_,⟨y,hy,_,eq⟩,j⟩ := realize (fair ad z) ci (typical_pair (o₀ _ ht') (s _ ht))
    exact ⟨y,eq,((k _).mp (j _ hy)).2⟩
  have dp := (IU224.orbitV L Q (V.root M)).mem (V.const E)
  have eq (r) (hr : IU222FO.Rows M L r) :
      P r ↔ M.mem (IU224.orbit M L Q (draw M L b r)) E := by
    unfold P IU224.sample; rw [subdraw sub hb hr]
  constructor
  · intro hB
    rcases decide_orbit z (countable_sub cj sub) hL Q E with w|w
    · exact w
    obtain ⟨D,hD,s⟩ := l _ dp.neg (w.imp fun r hr a => mt (eq _ hr).mpr a)
    exfalso
    apply u.proper
    apply IU224.combine u (u.meet _ _ hD c) hB (fun _ h => (M.empty_spec _ h).elim)
    intro t ht u'
    obtain ⟨h₁,h₂⟩ := (IU224.on_iff _ ((V.root M).mem (V.const C)) _).mp ht
    obtain ⟨y,e,v'⟩ := s _ h₁ h₂
    exact (v' (show M.mem (oldOrbit M J H L y) E from by rw [e]; exact ((v _).mp u').2)).elim
  intro h
  obtain ⟨D,hD,s⟩ := l _ dp (h.imp fun r hr a => (eq _ hr).mp a)
  apply IU224.combine u hD c (fun _ t => ((v _).mp t).1)
  intro t ht ht'
  obtain ⟨y,e,v'⟩ := s _ ht ht'
  exact (v _).mpr ⟨u.sub _ c _ ht',e ▸ v'⟩

end Joined224
