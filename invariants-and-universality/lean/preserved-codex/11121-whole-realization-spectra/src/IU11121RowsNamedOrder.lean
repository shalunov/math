import IU11121RowsLocalNames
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

variable {κ : Measured.Kind} {φ : Formula}

def IterandFormula (κ : Measured.Kind) (φ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ s : ℕ → M.obj,
    φ.holds M.mem s ↔ IterandData M κ (s 0) (s 1)

theorem name_dense [Countable V.obj] (P : Presentation O) (code : IterandFormula κ φ)
    (hp : O.valid p) :
    ∃ q, Forcing.Refines O q p ∧ ∃ a b, LocalNames V φ P.edges q a b := by
  obtain ⟨G,g,pg⟩ := generate O hp
  obtain ⟨C,E,h⟩ := iterand_exists (normalized P g) κ
  obtain ⟨a,rfl⟩ := as_name g C
  obtain ⟨b,rfl⟩ := as_name g E
  let s := push a (V.env b)
  have sat := (code _ (normalized P g) (g.name ∘ s)).mpr h
  obtain ⟨r,rg,k⟩ := (g.truth s φ).mp sat
  obtain ⟨q,_,qp,qr⟩ := g.directed _ pg _ rg
  exact ⟨q,qp,a,b,(interpret_iff P φ s qp.1).mpr (Forcing.monotone O s φ k qr)⟩

def NamesOrder (V : ZFCModel.{0}) (φ : Formula) (C E a b : V.obj) :=
  ∀ p, V.mem p C → LocalNames V (stableSentence φ) E p a b

theorem dNamesOrder (V : ZFCModel.{0}) (φ : Formula) (C E a b : ℕ) :
    V.D (fun s => NamesOrder V φ (s C) (s E) (s a) (s b)) :=
  D.every ((D.atom V 0 (C+1)).imp (dLocalNames V (stableSentence φ) (E+1) 0 (a+1) (b+1)))

theorem order_iff [Countable V.obj] (P : Presentation O) (code : IterandFormula κ φ) :
    NamesOrder V φ P.carrier P.edges a b ↔ ∀ (G : Set V.obj) (g : Generic O G),
      IterandData (extension P g) κ (g.name a) (g.name b) := by
  constructor
  · intro names G g
    obtain ⟨p,mp⟩ := g.nonempty
    have sat := (always_iff P (g.valid _ mp) (push a (V.env b)) φ).mp
      (names p ((P.valid _).mpr (g.valid _ mp))) G g mp
    exact (code _ (normalized P g) (g.name ∘ push a (V.env b))).mp sat
  intro h p mp
  apply (always_iff P ((P.valid _).mp mp) (push a (V.env b)) φ).mpr
  exact fun G g _ => (code _ (normalized P g) (g.name ∘ push a (V.env b))).mpr (h G g)

theorem name_order [Countable V.obj] (P : Presentation O) (code : IterandFormula κ φ) :
    ∃ a b, NamesOrder V φ P.carrier P.edges a b := by
  obtain ⟨D,hD⟩ := V.cut P.carrier (V.env P.edges)
    (fun z => ∃ a b, LocalNames V φ (z 1) (z 0) a b)
    (D.some (D.some (dLocalNames V φ 3 2 1 0)))
  have dense (p) (hp : O.valid p) : ∃ q, Forcing.Refines O q p ∧ V.mem q D := by
    obtain ⟨q,qp,h⟩ := name_dense P code hp
    exact ⟨_,qp,(hD _).mpr ⟨(P.valid _).mpr qp.1,h⟩⟩
  obtain ⟨A,sub,anti,meet⟩ := dense_frontier P (fun p m =>
    (P.valid _).mp ((hD p).mp m).1) dense
  obtain ⟨B,C,f,g,mf,mg,ev⟩ := local_names (A:=A) φ P.edges
    (fun p m => ((hD _).mp (sub p m)).2)
  obtain ⟨a,ha⟩ := mix_names (P:=P) anti mf
  obtain ⟨b,hb⟩ := mix_names (P:=P) anti mg
  refine ⟨a,b,(order_iff P code).mpr ?_⟩
  intro G h
  obtain ⟨p,pg,mp⟩ := meet G h
  rw [ha G h _ mp pg,hb G h _ mp pg]
  let e := push (V.app f p) (V.env (V.app g p))
  exact (code _ (normalized P h) (h.name ∘ e)).mp ((satisfaction P h φ e).mpr ⟨p,pg,ev p mp⟩)

end
end IU11121.Spectra.FreshRows
