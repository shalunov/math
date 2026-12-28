import IU11121RowsRelativeMix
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

theorem supply_name [Countable V.obj] (P : Presentation O) (p : V.obj)
    {R₀ : ∀ W : ZFCModel.{0}, (ℕ → W.obj) → Prop} (d₀ : UniversalCode R₀)
    (σ : ℕ → V.obj) (total : ∀ G (g : Generic O G), p ∈ G →
      ∃ x, R₀ (extension P g) (push x (g.name ∘ σ))) :
    ∃ n, ∀ G (g : Generic O G), p ∈ G →
      R₀ (extension P g) (push (g.name n) (g.name ∘ σ)) := by
  obtain ⟨φ,code⟩ := d₀
  let test : GroundRelation V := fun z a x => Interpret V (z 0) (push x (fun i => z (i+1))) φ a
  have d : InternallyCodedRelation V test :=
    fun ι a x => dPush V φ (ι 0) a x (fun j => ι (j+1))
  have comp (G) (g : Generic O G) (x : V.obj) :
      φ.holds g.mem (g.name ∘ push x σ) ↔
        R₀ (extension P g) (push (g.name x) (g.name ∘ σ)) := by
    rw [show g.name ∘ push x σ = push (g.name x) (g.name ∘ σ) from by
      funext i;cases i <;> rfl]
    exact code _ (normalized P g) _
  obtain ⟨n,ev⟩ := mix_below P p d (push P.edges σ) (by
    intro a ap
    obtain ⟨G,g,ag⟩ := generate O ap.1
    obtain ⟨y,sat⟩ := total G g (g.weaker a ag p ap)
    obtain ⟨x,rfl⟩ := as_name g y
    obtain ⟨b,bg,k⟩ := (g.truth (push x σ) φ).mp ((comp G g x).mpr sat)
    obtain ⟨c,_,ca,cb⟩ := g.directed _ ag _ bg
    exact ⟨c,ca,x,(interpret_iff P φ (push x σ) ca.1).mpr (Forcing.monotone O _ _ k cb)⟩)
  refine ⟨n,?_⟩
  intro G g pg
  obtain ⟨a,ag,x,h,eq⟩ := ev G g pg
  rw [eq]
  exact (comp G g x).mp ((g.truth (push x σ) φ).mpr
    ⟨a,ag,(interpret_iff P φ (push x σ) (g.valid _ ag)).mp h⟩)

def Calibrates (V : ZFCModel.{0}) (κ : Measured.Kind) (C E Φ N : V.obj) :=
  Scale V.toSets Φ N ∧
    (∀ a, V.mem a C ↔ InternalTree.Condition V.toSets κ Φ N a) ∧
    ∀ a b, V.atPair E a b ↔ InternalTree.Condition V.toSets κ Φ N a ∧
      InternalTree.Condition V.toSets κ Φ N b ∧ InternalTree.Refines V.toSets a b

theorem UniversalCode.calibration (d : Measured.Kind) (c e a b : Nat) :
    UniversalCode (fun M s => Calibrates M d (s c) (s e) (s a) (s b)) := by
  unfold Calibrates
  repeat' first | apply UniversalCode.scaleC | apply UniversalCode.conditionC |
    apply UniversalCode.refineC | apply UniversalCode.entry | apply UniversalCode.atom |
    apply UniversalCode.both | apply UniversalCode.iff | apply UniversalCode.every

end
end IU11121.Spectra.FreshRows
