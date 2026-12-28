import LoomRanks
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

theorem wire_up (e : Inclusion V E) (T i a n j : V.obj) :
    Wire E (e.j T) (e.j i) (e.j a) (e.j n) (e.j j) ↔ Wire V T i a n j := by
  constructor
  · rintro ⟨_,_,rfl,rfl,l⟩
    rw [←e.ordered,←e.ordered,e.graph] at l
    exact ⟨_,_,rfl,rfl,l⟩
  rintro ⟨_,_,rfl,rfl,l⟩
  exact ⟨_,_,e.ordered _ _,e.ordered _ _,(e.graph _ _ _).mpr l⟩

theorem narrow_up (w : Narrow V X Y T L) (e : Inclusion V E) :
    Narrow E (e.j X) (e.j Y) (e.j T) (e.j L) := by
  intro i a n j u b c q r t d
  obtain ⟨_,b₀,rfl⟩ := (digit e _).mp b
  obtain ⟨_,c₀,rfl⟩ := (digit e _).mp c
  obtain ⟨_,r₀,rfl⟩ := (digit e _).mp r
  obtain ⟨_,t₀,rfl⟩ := (digit e _).mp t
  exact (e.graph _ _ _).mpr (w _ _ _ _ ((e.mem _ _).mp u) b₀ c₀
    ((e.graph _ _ _).mp q) r₀ t₀ ((wire_up e _ _ _ _ _).mp d))

theorem network_narrow {T₁ : V.obj} (sys : System V P L T D₀ φ ψ) (v : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (h : Network V ζ Γ P b X Y T₁ S) : Narrow V X Y T₁ S := by
  intro i a n j m u y _ t r d
  obtain ⟨x,x₀,x₁⟩ := (h.2.2.1 _ _ _ _ u y t r).mp d
  have p₀ := (h.1 _ u).mp m
  obtain ⟨_,_,l,q⟩ := sys.iter.supports _ p₀
  have b₀ := l _ ((q _).mp ⟨_,x₀⟩)
  obtain ⟨_,z⟩ := cut_exists V P (V.app b a)
  obtain ⟨_,w⟩ := cut_exists V P (V.succ (V.app b a))
  obtain ⟨s,_⟩ := mount sys b₀ z w
  obtain ⟨_,_,_,_,e⟩ := unpack v sys c s
  obtain ⟨j₀,j₁⟩ := (z _).mp ((e _ _ _ _).mp x₁).1
  exact (h.2.2.2 _ _ u r).mpr ⟨p₀,j₀,_,⟨_,x₀⟩,j₁⟩

theorem network_program {T₁ : V.obj} (sys : System V P L T D₀ φ ψ)
    (v : Workbook V φ θ P L π k Γ) (c : Encodes θ Printed)
    (m : V.Map b V.omega A) (h : Network V ζ Γ P b X Y T₁ S) :
    (∃ f, Machine V π X Y T₁ S f) ∧
    ∀ {E : ZFCModel.{0}} (e : Inclusion V E),
      ∃ f, Machine E (e.j π) (e.j X) (e.j Y) (e.j T₁) (e.j S) f := by
  let id₀ : Inclusion V V := ⟨id,fun _ _ h => h,fun _ _ =>
    ⟨fun t => ⟨_,t,rfl⟩,fun ⟨_,t,g⟩ => g ▸ t⟩⟩
  have d := network_narrow sys v c h
  exact ⟨compile d (network_rank sys.iter m h id₀) π,fun e =>
    compile (narrow_up d e) (network_rank sys.iter m h e) (e.j π)⟩

end IU13B2.Dyadic.InternalTree.Loom
