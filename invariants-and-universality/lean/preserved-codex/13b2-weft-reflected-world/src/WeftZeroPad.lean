import WeftCoordinate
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

theorem no_coordinate (c : Cut V P J Q) (M : Presentation O) (h : Generic O G)
    (z : ∀ p ∈ G, V.mem p Q) (w : Watcher V ζ π Γ P B)
    {s : (extension M h).obj} (r : Collects (extension M h) ((checkInclusion M h).j V.omegaTwo)
      ((checkInclusion M h).j B) (filterObj M h) s) (a₀ : V.mem a V.omegaTwo) (a₁ : ¬ V.mem a J) :
    let E := extension M h
    let e := checkInclusion M h
    E.app s (e.j a) = E.empty := by
  intro E e
  apply E.laws.ext
  intro n
  refine iff_of_false ?_ (E.laws.empty_spec _)
  intro i
  obtain ⟨m,m₀,rfl⟩ := (digit e _).mp ((E.laws.power_spec _ _).mp (r.1.2 _ ((e.mem _ _).mpr a₀)).1 _ i)
  obtain ⟨p,y,x,_,_,l,_⟩ := (unpack_digit M h w (fun _ i => ((c _).mp (z _ i)).1) r a₀ m₀).mp i
  exact a₁ (((c _).mp (z _ y)).2 _ ⟨x,l⟩)

theorem prefix_machine (it : Iteration V Q L T D₀) (sig : PriorSignals V ζ Γ Q L)
    (m : V.Map b V.omega A) (h : Network V ζ Γ Q b X Y T₁ S) (π : V.obj) :
    (∃ f, Machine V π X Y T₁ S f) ∧
    ∀ {E : ZFCModel.{0}} (e : Inclusion V E),
      ∃ f, Machine E (e.j π) (e.j X) (e.j Y) (e.j T₁) (e.j S) f := by
  let id₀ : Inclusion V V := ⟨id,fun _ _ h => h,fun _ _ =>
    ⟨fun t => ⟨_,t,rfl⟩,fun ⟨_,t,g⟩ => g ▸ t⟩⟩
  have d := cut_narrow sig h
  exact ⟨compile d (network_rank it m h id₀) π,fun e =>
    compile (narrow_up d e) (network_rank it m h e) (e.j π)⟩

end IU13B2.Dyadic.InternalTree.Loom
