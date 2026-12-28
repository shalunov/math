import IU11121RowsTailMatch
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

def PredenseBelow (O : Forcing.Order V.toSets) (p B : V.obj) :=
  ∀ r, Forcing.Refines O r p → ∃ w z, V.mem w B ∧
    Forcing.Refines O z r ∧ Forcing.Refines O z w

def PrefixAlternatives (d : MeasuredIteration V Z J) (j u B : V.obj) :=
  ∀ v, Forcing.Refines (d.stages j).forcing v u →
    ∃ z w b, Forcing.Refines (d.stages j).forcing z v ∧ V.mem w B ∧
      Forcing.Prefix V.toSets w j b ∧ Forcing.Refines (d.stages j).forcing z b

theorem prefix_choices (d : MeasuredIteration V Z J)
    (P : Presentation (d.stages j).forcing) (alts : PrefixAlternatives d j u B) :
    ∃ A f, V.Map f A B ∧ ApartConditions V P.edges A ∧
      (∀ a, V.mem a A → ∃ b, Forcing.Prefix V.toSets (V.app f a) j b ∧
        Forcing.Refines (d.stages j).forcing a b) ∧
      ∀ G, Generic (d.stages j).forcing G → u ∈ G → ∃ a ∈ G, V.mem a A := by
  obtain ⟨D,hD⟩ := V.cut P.carrier (push B (push j (V.env P.edges)))
    (fun z => ∃ w b, V.mem w (z 1) ∧ Forcing.Prefix V.toSets w (z 2) b ∧
      V.atPair (z 3) (z 0) b) (by unfold Forcing.Prefix; sets16410)
  obtain ⟨A,sub,anti,meet⟩ := relative_frontier P u
    (D:=D) (fun _ m => (P.valid _).mp ((hD _).mp m).1) (by
      intro v vu
      obtain ⟨z,w,b,zv,m,pb,zb⟩ := alts _ vu
      exact ⟨z,zv,(hD _).mpr ⟨(P.valid _).mpr zv.1,w,b,m,pb,(P.edge _ _).mpr zb⟩⟩)
  obtain ⟨R,rr⟩ := V.relate A B (push j (V.env P.edges))
    (fun z => ∃ b, Forcing.Prefix V.toSets (z 1) (z 2) b ∧ V.atPair (z 3) (z 0) b)
    (by unfold Forcing.Prefix; sets16410)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro a ma
    obtain ⟨w,b,mw,pb,ab⟩ := ((hD _).mp (sub _ ma)).2
    exact ⟨w,mw,b,pb,ab⟩)
  refine ⟨A,f,mf,anti,?_,meet⟩
  intro a ma
  obtain ⟨b,pb,ab⟩ := ev _ ma
  exact ⟨b,pb,(P.edge _ _).mp ab⟩

theorem prefix_predense [Countable V.obj] (d : MeasuredIteration V Z J)
    (mj : V.mem j J) (pr : Forcing.Prefix V.toSets p j u) (hp : d.order.valid p)
    (pred : PredenseBelow d.order p B) : PrefixAlternatives d j u B := by
  intro v vu
  obtain ⟨r,rp,rv⟩ := lift_initial mj hp pr vu
  obtain ⟨w,z,mw,zr,zw⟩ := pred r rp
  obtain ⟨x,px⟩ := prefix_exists V z j
  obtain ⟨b,pb⟩ := prefix_exists V w j
  exact ⟨x,w,b,(zr.2.2.2 j mj x v px rv).1,mw,pb,(zw.2.2.2 j mj x b px pb).1⟩

end
end IU11121.Spectra.FreshRows
