import IU11121RowsRenewName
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

theorem readCodeD (V : ZFCModel.{0}) (φ : Formula) (E u x y q T : Nat) :
    V.D (fun z => ReadCode V φ (z E) (z u) (z x) (z y) (z q) (z T)) := by
  refine (dInterpret V (stableSentence φ) E u
    (push x (push y (push q (fun _ => T))))).congr ?_
  intro z
  have eq : (fun j => z (push x (push y (push q (fun _ => T))) j)) =
      push (z x) (push (z y) (push (z q) (V.env (z T)))) := by
    funext j
    match j with
    | 0 | 1 | 2 | _+3 => rfl
  rw [eq]
  exact Iff.rfl

theorem read_nearby (P : Presentation O) (g : Generic O G₀)
    (h : TreeReads (extension P g) κ (g.name x) (g.name y) (g.name q) (g.name T)) :
    ∃ r ∈ G₀, LocalRead P κ r x y q T := by
  let e := push x (push y (push q (V.env T)))
  obtain ⟨φ,code⟩ := UniversalCode.readsC κ 0 1 2 3
  obtain ⟨r,rg,k⟩ := (g.truth e φ).mp ((code _ (normalized P g) (g.name ∘ e)).mpr h)
  exact ⟨r,rg,fun _ l m => (code _ (normalized P l) (l.name ∘ e)).mp
    ((l.truth _ _).mpr ⟨r,m,k⟩)⟩

def RestrictRead (V : ZFCModel.{0}) (φ : Formula) (E v x y q i A : V.obj) :=
  ∃ B T, V.sub B A ∧ FiniteSet V B ∧ ProjectedColumn V B i T ∧ ReadCode V φ E v x y q T

theorem restrictReadD (V : ZFCModel.{0}) (φ : Formula) (E v x y q i A : Nat) :
    V.D (fun z => RestrictRead V φ (z E) (z v) (z x) (z y) (z q) (z i) (z A)) := by
  unfold RestrictRead FiniteSet ProjectedColumn
  repeat' first | apply readCodeD | apply prefixD | apply D.atPair | apply D.sub |
    apply D.equi | apply D.some | apply D.every | apply D.both | apply D.iff |
    apply D.atom | apply liftatom | apply tOmega | apply tIndex

theorem restrict_reads [Countable V.obj] (d : MeasuredIteration V Z J) (mi : V.mem i J)
    (P : Presentation (d.stages i).forcing) (valid : ∀ w, V.mem w D → d.order.valid w)
    (col : ProjectedColumn V D i T) (rd : LocalRead P κ u x y q T) :
    ∃ A, DenseBelow (d.stages i).forcing u A ∧ ∀ v, V.mem v A →
      ∃ B U, V.sub B D ∧ FiniteSet V B ∧ ProjectedColumn V B i U ∧ LocalRead P κ v x y q U := by
  obtain ⟨φ,code⟩ := UniversalCode.readsC κ 0 1 2 3
  obtain ⟨A,hA⟩ := V.cut P.carrier
    (push P.edges (push u (push x (push y (push q (push i (V.env D)))))))
    (fun z => V.atPair (z 1) (z 0) (z 2) ∧ RestrictRead V φ (z 1) (z 0)
      (z 3) (z 4) (z 5) (z 6) (z 7))
    ((ZFCModel.D.atPair V 1 0 2).both (restrictReadD V φ 1 0 3 4 5 6 7))
  refine ⟨A,⟨fun _ m => (P.edge _ _).mp ((hA _).mp m).2.1,?_⟩,?_⟩
  · intro v vu
    obtain ⟨G,g,vg⟩ := generate _ vu.1
    obtain ⟨B,U,sb,fb,cu,h⟩ := small_column d mi P valid col g (rd G g (g.weaker _ vg _ vu))
    obtain ⟨r,rg,k⟩ := read_nearby P g h
    obtain ⟨t,_,tv,tr⟩ := g.directed v vg r rg
    refine ⟨t,(hA _).mpr ⟨(P.valid _).mpr tv.1,(P.edge _ _).mpr (tv.trans vu),
      B,U,sb,fb,cu,(read_code_iff P (κ:=κ) code tv.1).mpr ?_⟩,tv⟩
    exact fun H l m => k H l (l.weaker _ m _ tr)
  intro v mv
  obtain ⟨c,_,B,U,sb,fb,cu,h⟩ := (hA _).mp mv
  exact ⟨B,U,sb,fb,cu,(read_code_iff P (κ:=κ) code ((P.valid _).mp c)).mp h⟩

end
end IU11121.Spectra.FreshRows
