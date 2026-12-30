import B2SectionStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

theorem observe_prefix (V : ZFCModel.{0}) (x n : V.obj) : ∃ u, takeBits V x n u := by
  obtain ⟨u,w⟩ := V.cut n (V.env x) (fun s => V.mem (s 0) (s 1)) (by sets16410)
  exact ⟨u,w⟩

theorem recordedStems.sectionAt (p : recordedStems V F d Y R K)
    (s : observes V K x X) : ClosedSectionTree V F d Y R x X := by
  intro i
  rw [s]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨n,u,j,h,r⟩
    obtain ⟨_,a,b,f,t,c,w,e,g,m,k,l⟩ := (p _ _ _).mp r
    exact ⟨n,a,b,f,j,t,c,w,e,fun q v =>
      (and_iff_right v).symm.trans ((h q).symm.trans ((g q).trans (and_iff_right v))),m,k,l⟩
  rintro ⟨n,a,b,f,j,t,c,w,e,v,m,k,l⟩
  obtain ⟨u,h⟩ := observe_prefix V x n
  refine ⟨n,u,j,h,(p _ _ _).mpr ⟨j,a,b,f,t,c,w,e,?_,m,k,l⟩⟩
  exact fun i => (h i).trans (and_congr_right (v i))

def sectionArrows (V : ZFCModel.{0}) (F d J : V.obj) :=
  ∀ i j, V.mem i V.omega → V.mem j V.omega → (V.atPair J i j ↔
    ∃ a b, V.mem a F ∧ V.mem b F ∧ V.atPair d a i ∧ V.atPair d b j ∧ child V V.omega a b)

theorem sectionArrows.make (V : ZFCModel.{0}) (F d : V.obj) :
    ∃ J, sectionArrows V F d J := by
  obtain ⟨J,r⟩ := V.relate V.omega V.omega (push F (push d (V.env V.omega)))
    (fun s => ∃ a b, V.mem a (s 2) ∧ V.mem b (s 2) ∧ V.atPair (s 3) a (s 0) ∧
      V.atPair (s 3) b (s 1) ∧ child V (s 4) a b) (by unfold child; sets16410)
  exact ⟨J,r.2⟩

def fallsOn (V : ZFCModel.{0}) (J X f : V.obj) :=
  ∀ i j, V.mem i X → V.mem j X → V.atPair J i j → V.mem (V.app f j) (V.app f i)

theorem sectionArrows.ranks (e : sectionArrows V F d J) (r : real V X) :
    fallsOn V J X f ↔ encodedDrop V F d X f := by
  have sub : V.sub X V.omega := (V.laws.power_spec _ _).mp r
  constructor
  · intro p a b i j m n u v l k w
    exact p _ _ l k ((e _ _ (sub _ l) (sub _ k)).mpr ⟨a,b,m,n,u,v,w⟩)
  intro p i j l k z
  obtain ⟨_,_,a,b,c,d,w⟩ := (e _ _ (sub _ l) (sub _ k)).mp z
  exact p _ _ _ _ a b c d l k w

end IU13B2.Dyadic.InternalTree.Loom
