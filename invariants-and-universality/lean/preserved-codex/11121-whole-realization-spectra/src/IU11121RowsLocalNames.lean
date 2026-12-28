import IU11121RowsNameMix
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
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

theorem witness_function {R₀ : GroundRelation V} (d : InternallyCodedRelation V R₀)
    (e : ℕ → V.obj) (total : ∀ p, V.mem p A → ∃ a, R₀ e p a) :
    ∃ B f, V.Map f A B ∧ ∀ p, V.mem p A → R₀ e p (V.app f p) := by
  obtain ⟨B,hB⟩ := ground_internal_witness_bound (ground_transitive_cover V) d e A
  obtain ⟨r,hr⟩ := V.relate A B e (fun z => R₀ (fun n => z (n+2)) (z 0) (z 1)) (d (fun i => i+5) 0 1)
  obtain ⟨f,mf,v⟩ := select hr (fun p mp => hB p mp (total _ mp))
  exact ⟨B,f,mf,v⟩

def LocalNames (V : ZFCModel.{0}) (φ : Formula) (e p a b : V.obj) :=
  Interpret V e (push a (V.env b)) φ p

theorem dLocalNames (V : ZFCModel.{0}) (φ : Formula) (e p a b : ℕ) :
    V.D (fun s => LocalNames V φ (s e) (s p) (s a) (s b)) :=
  dPush V φ e p a (fun _ => b)

theorem local_names (φ : Formula) (e : V.obj)
    (total : ∀ p, V.mem p A → ∃ a b, LocalNames V φ e p a b) :
    ∃ B C f g, V.Map f A B ∧ V.Map g A C ∧
      ∀ p, V.mem p A → LocalNames V φ e p (V.app f p) (V.app g p) := by
  let left : GroundRelation V := fun z p a => ∃ b, LocalNames V φ (z 0) p a b
  have dl : InternallyCodedRelation V left := fun ι p a =>
    D.some (dLocalNames V φ (ι 0+1) (p+1) (a+1) 0)
  obtain ⟨B,f,mf,ev⟩ := witness_function dl (V.env e) total
  let right : GroundRelation V := fun z p b =>
    ∃ a, V.atPair (z 1) p a ∧ LocalNames V φ (z 0) p a b
  have dr : InternallyCodedRelation V right := fun ι p b =>
    D.some ((D.atPair V (ι 1+1) (p+1) 0).both (dLocalNames V φ (ι 0+1) (p+1) 0 (b+1)))
  obtain ⟨C,g,mg,value⟩ := witness_function (A:=A) dr (push e (V.env f)) (by
    intro p mp
    obtain ⟨b,h⟩ := ev p mp
    exact ⟨b,_,(mf.2 _ mp).2,h⟩)
  refine ⟨B,C,f,g,mf,mg,?_⟩
  intro p mp
  obtain ⟨a,k,h⟩ := value _ mp
  rw [map_at mf (show V.atPair f p a from k)]
  exact h

end
end IU11121.Spectra.FreshRows
