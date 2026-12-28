import WeftProgramBits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

theorem responses (M : Presentation O) (g : Generic O G) (ζ : Formula) (Γ a x : V.obj) :
    ∃ s, Decoded V (checkInclusion M g) G ζ Γ a x s := by
  let E := extension M g
  let e := checkInclusion M g
  obtain ⟨Y,h⟩ := V.relate V.omega M.carrier (push Γ (push a (V.env x))) (fun s =>
    Yes V ζ (s 2) (s 3) (s 4) (s 0) (s 1)) (by
      obtain ⟨_,v⟩ := yesF ζ 5 6 7 0 1
      exact ⟨_,v V⟩)
  change V.Rel V.omega M.carrier Y (fun n p => Yes V ζ Γ a x n p) at h
  obtain ⟨s,t⟩ := E.cut E.omega (push (filterObj M g) (E.env (e.j Y)))
    (fun v => ∃ p, E.mem p (v 1) ∧ E.atPair (v 2) (v 0) p) (by int16410)
  have w : Visible e (filterObj M g) G := filter_mem M g
  refine ⟨s,(E.laws.power_spec _ _).mpr (fun _ u => ((t _).mp u).1),?_⟩
  intro n k
  rw [t,and_iff_right ((digit e _).mpr ⟨_,k,rfl⟩)]
  constructor
  · rintro ⟨p,u,l⟩
    obtain ⟨q,q₀,rfl⟩ := (w _).mp u
    exact ⟨q,q₀,(h.2 _ _ k ((M.valid _).mpr (g.valid _ q₀))).mp ((e.graph _ _ _).mp l)⟩
  rintro ⟨p,u,l⟩
  exact ⟨_,(w _).mpr ⟨_,u,rfl⟩,(e.graph _ _ _).mpr
    ((h.2 _ _ k ((M.valid _).mpr (g.valid _ u))).mpr l)⟩

theorem test_response (M : Presentation O) (g : Generic O G)
    (w : Watcher V ζ π Γ P B) (incl : ∀ p ∈ G, V.mem p P) (u : Grid V π)
    {s : (extension M g).obj}
    (l : Collects (extension M g) ((checkInclusion M g).j V.omegaTwo)
      ((checkInclusion M g).j B) (filterObj M g) s)
    (a₀ : V.mem a V.omegaTwo) (x : V.obj) :
    let E := extension M g
    let e := checkInclusion M g
    At V e G ζ π Γ a x (E.app s (e.j a)) ↔ InstructionTest V ζ π Γ a x G := by
  intro E e
  have y := (l.1.2 _ ((e.mem _ _).mpr a₀)).1
  have z := fun n h => unpack_digit (n := n) M g w incl l a₀ h
  constructor
  · rintro ⟨r,k,t⟩
    exact (program_bits u k y z).mp t
  intro t
  obtain ⟨r,k⟩ := responses M g ζ Γ a x
  exact ⟨r,k,(program_bits u k y z).mpr t⟩

end IU13B2.Dyadic.InternalTree.Loom
