import IU13BDerivedNormal

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

/-- A single set of the model indexes the measures. A seed z in j(κ)
selects the subsets of κ whose image contains z. -/
def Rows (M : ZFCModel.{0}) (κ j R : M.obj) :=
  M.Map R (M.app j κ) (M.power (M.power κ)) ∧
    ∀ z, M.mem z (M.app j κ) → Fiber M κ j z (M.app R z) ∧
      (¬M.mem z κ → Ultra M κ (M.app R z)) ∧ (z = κ → Normal M κ (M.app R z))

theorem rows (h : Domain M X N j κ) : ∃ R, Rows M κ j R := by
  obtain ⟨T,u⟩ := M.relate (M.app j κ) (M.power (M.power κ)) (push j (M.env κ))
    (fun s => ∀ A, M.mem A (s 1) ↔ M.sub A (s 3) ∧
      ∃ y, M.atPair (s 2) A y ∧ M.mem (s 0) y) (by int16410)
  change M.Rel (M.app j κ) (M.power (M.power κ)) T
    (fun z U => ∀ A, M.mem A U ↔ M.sub A κ ∧ ∃ y, M.atPair j A y ∧ M.mem z y) at u
  have a (z U) : Fiber M κ j z U ↔
      (∀ A, M.mem A U ↔ M.sub A κ ∧ ∃ y, M.atPair j A y ∧ M.mem z y) := by
    have l (A) : (M.sub A κ ∧ M.mem z (M.app j A)) ↔
        M.sub A κ ∧ ∃ y, M.atPair j A y ∧ M.mem z y :=
      and_congr_right fun i => ⟨fun t => ⟨_,(h.elem.1.2 A (h.sets _ i)).2,t⟩,
        fun ⟨_,e,m⟩ => (map_at h.elem.1 e).symm ▸ m⟩
    exact ⟨fun r A => (r A).trans (l A),fun r A => (r A).trans (l A).symm⟩
  obtain ⟨R,m,k⟩ := select u (fun z _ => by
    obtain ⟨U,f⟩ := fiber h z
    exact ⟨U,(M.laws.power_spec _ _).mpr (fun _ t =>
      (M.laws.power_spec _ _).mpr ((f _).mp t).1),(a _ _).mp f⟩)
  refine ⟨R,m,?_⟩
  intro z w
  have b := (a _ _).mpr (k _ w)
  exact ⟨b,ultra h b w,fun e => normal h (show Fiber M κ j κ (M.app R z) from by
    subst z; exact b)⟩

/-- A single measure-one set with decisions matching its defining
seed for all members of a short sequence, even for nonstandard lengths. -/
theorem along (h : Domain M X N j κ) (k : Fiber M κ j z U)
    (m : M.mem z (M.app j κ)) (u : M.mem d κ)
    (ft : M.Map f d (M.power κ)) :
    ∃ Y, M.mem Y U ∧ ∀ i, M.mem i d → ∀ a, M.mem a Y →
      (M.mem a (M.app f i) ↔ M.mem z (M.app j (M.app f i))) := by
  obtain ⟨B,t⟩ := M.relate d U (push f (push j (push z (M.env κ))))
    (fun s => ∃ A b, M.atPair (s 2) (s 0) A ∧ M.atPair (s 3) A b ∧
      ∀ x, M.mem x (s 1) → (M.mem x A ↔ M.mem (s 4) b)) (by int16410)
  change M.Rel d U B (fun i Y => ∃ A b, M.atPair f i A ∧ M.atPair j A b ∧
    ∀ x, M.mem x Y → (M.mem x A ↔ M.mem z b)) at t
  obtain ⟨g,v,w⟩ := select t (fun i l => by
    obtain ⟨r,p⟩ := ft.2 _ l
    have s := (M.laws.power_spec _ _).mp r
    have q := (h.elem.1.2 _ (h.sets _ s)).2
    by_cases b : M.mem z (M.app j (M.app f i))
    · exact ⟨_,(k _).mpr ⟨s,b⟩,_,_,p,q,fun _ r => iff_of_true r b⟩
    obtain ⟨L,y⟩ := Emb.difference M κ (M.app f i)
    exact ⟨L,(differences h k m s y).mpr (fun a => b ((k _).mp a).2),_,_,p,q,
      fun _ r => iff_of_false ((y _).mp r).2 b⟩)
  obtain ⟨Y,r,l⟩ := simultaneous h k m u v
  refine ⟨Y,r,?_⟩
  intro i j₀ x y
  obtain ⟨A,b,p,q,d⟩ := w i j₀
  rw [map_at ft p,map_at h.elem.1 q]
  exact d _ (l _ j₀ _ y)

end IU13B1.Derived
