import B2RankFall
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

def rowStamp (V : ZFCModel.{0}) (K i n u : V.obj) :=
  ∃ z, z = V.ordered n u ∧ V.atPair K i z

def recordedStems (V : ZFCModel.{0}) (F d Y R K : V.obj) :=
  ∀ i n u, rowStamp V K i n u ↔
    V.mem n V.omega ∧ ∃ s b f, V.Map s n V.omega ∧ V.mem s F ∧ V.atPair d s i ∧
      real V b ∧ takeBits V b n u ∧ V.mem f Y ∧ V.sub s f ∧ V.atPair R b f

theorem recordedStems.make (V : ZFCModel.{0}) {F d : V.obj} (m : V.Map d F V.omega)
    (Y R : V.obj) : ∃ K, recordedStems V F d Y R K := by
  obtain ⟨W,c⟩ := V.cartesian V.omega (C V)
  obtain ⟨K,r⟩ := V.relate V.omega W (push F (push d (push Y (push R (push (C V)
      (V.env V.omega)))))) (fun q => ∃ n u, q 1 = V.ordered n u ∧ V.mem n (q 7) ∧
      ∃ s b f, V.Map s n (q 7) ∧ V.mem s (q 2) ∧ V.atPair (q 3) s (q 0) ∧
        V.mem b (q 6) ∧ takeBits V b n u ∧ V.mem f (q 4) ∧ V.sub s f ∧ V.atPair (q 5) b f)
    (by unfold takeBits; sets16410)
  refine ⟨K,?_⟩
  intro i n u
  constructor
  · rintro ⟨_,rfl,h⟩
    obtain ⟨a,b,l,e,t⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    obtain ⟨_,_,v,g⟩ := (r.2 _ _ l e).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
    exact g
  rintro ⟨a,s,b,f,z,k,l,p,t,v,j,e⟩
  have us : V.mem u (C V) := (V.laws.power_spec _ _).mpr fun i h =>
    V.omega_ord.1 _ a _ ((t i).mp h).1
  exact ⟨_,rfl,(r.2 _ _ (pair_domain m l).2 ((c _).mpr ⟨_,_,a,us,rfl⟩)).mpr
    ⟨_,_,rfl,a,s,b,f,z,k,l,p,t,v,j,e⟩⟩

def observes (V : ZFCModel.{0}) (K x X : V.obj) :=
  ∀ i, V.mem i X ↔ V.mem i V.omega ∧
    ∃ n u, V.mem n V.omega ∧ takeBits V x n u ∧ rowStamp V K i n u

theorem observe_set (V : ZFCModel.{0}) (K x : V.obj) : ∃ X, observes V K x X := by
  obtain ⟨X,w⟩ := V.cut V.omega (push K (push x (V.env V.omega)))
    (fun s => ∃ n u, V.mem n (s 3) ∧ takeBits V (s 2) n u ∧ rowStamp V (s 1) (s 0) n u)
    (by unfold takeBits rowStamp; sets16410)
  exact ⟨X,w⟩

end IU13B2.Dyadic.InternalTree.Loom
