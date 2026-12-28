import IU13BDerivedDecision

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Safety
variable {p L D E F B C W T V I x y i u e v μ : M.obj}

/-- An internal selector of large sets for the actual finite views of
one play. The additional cell restricts the allowed state at each step. -/
theorem weighted (h : Domain M X N j κ)
    (r : Rows M κ j R) (m : M.Map a M.omega (M.app j κ))
    (c : Complete M κ W μ) (su : M.sub u e) (sv : M.sub v e)
    (match₀ : ∀ i, M.mem i M.omega → ∀ z, View M i i x e u v z →
      Matches M κ W z (M.app R (M.app a i)))
    (t : ∀ z, M.mem z T ↔ Shape M M.omega z False)
    (d : M.Map F T (M.power κ)) (large : ∀ z, M.mem z T → M.atPair μ z (M.app F z))
    (cells : M.Map C M.omega (M.power κ))
    (big : ∀ i, M.mem i M.omega → M.mem (M.app C i) (M.app R (M.app a i))) :
    ∃ f, M.Map f M.omega (M.power κ) ∧ ∀ i, M.mem i M.omega →
      M.mem (M.app f i) (M.app R (M.app a i)) ∧ M.sub (M.app f i) (M.app C i) ∧
        ∀ z, View M i i x e u v z → M.sub (M.app f i) (M.app F z) := by
  obtain ⟨P,b⟩ := M.relate M.omega (M.power κ)
    (push x (push e (push u (push v (push C (M.env F))))))
    (fun s => ∃ z Y B, View M (s 0) (s 0) (s 2) (s 3) (s 4) (s 5) z ∧
      M.atPair (s 6) (s 0) Y ∧ M.atPair (s 7) z B ∧ meet M Y B (s 1))
    (by unfold View part meet; int16410)
  change M.Rel M.omega (M.power κ) P (fun i A => ∃ z Y B,
    View M i i x e u v z ∧ M.atPair C i Y ∧ M.atPair F z B ∧ meet M Y B A) at b
  obtain ⟨f,k,l⟩ := select b (fun i hi => by
    obtain ⟨z,hz⟩ := view_exists hi hi x e u v
    have j₀ := (t _).mpr (view_shape hz hi (.inr ⟨id,rfl⟩) su sv)
    obtain ⟨A,b₀⟩ := Emb.intersection M (M.app C i) (M.app F z)
    exact ⟨A,(M.laws.power_spec _ _).mpr (fun _ p =>
      (M.laws.power_spec _ _).mp (cells.2 _ hi).1 _ ((b₀ _).mp p).1),
      z,_,_,hz,(cells.2 _ hi).2,(d.2 _ j₀).2,b₀⟩)
  refine ⟨f,k,?_⟩
  intro i hi
  obtain ⟨z,B,D,hz,p,q,w⟩ := l i hi
  rw [←map_at cells p,←map_at d q] at w
  have s := view_shape hz hi (later := False) (.inr ⟨id,rfl⟩) su sv
  have j₀ := (t _).mpr s
  have y := (m.2 _ hi).1
  have k₀ := (r.2 _ y).1
  have z₀ := positive h k₀ y c s (match₀ i hi z hz)
    ((M.laws.power_spec _ _).mp (d.2 _ j₀).1) (large _ j₀)
  have l₀ := (k₀ _).mp (big i hi)
  have t₀ := (k₀ _).mp z₀
  have r₀ := (M.laws.power_spec _ _).mp (k.2 i hi).1
  have v₀ := h.elem.transfer3 ((((Emb.member M 3 0).and (Emb.member M 3 1)).imp
    (Emb.member M 3 2)).all 3) (h.sets _ l₀.1) (h.sets _ t₀.1) (h.sets _ r₀)
  refine ⟨(k₀ _).mpr ⟨r₀,v₀.mp (fun _ _ g => (w _).mpr g) _
    (h.target _ (h.elem.1.2 _ h.point).1 _ y) ⟨l₀.2,t₀.2⟩⟩,fun _ b => ((w _).mp b).1,?_⟩
  intro z' hz'
  rw [single_view hz' hz]
  exact fun _ a => ((w _).mp a).2

end IU13B1.Derived
