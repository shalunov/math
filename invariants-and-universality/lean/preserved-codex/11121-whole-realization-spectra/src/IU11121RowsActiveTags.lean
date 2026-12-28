import IU11121RowsDecisionClub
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

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {it : MeasuredIteration V Z V.omegaTwo}

def ActiveTags (it : MeasuredIteration V Z V.omegaTwo) (book : ScaleBook it)
    (φ : Formula) (B A i L : V.obj) :=
  ∀ z, V.mem z L ↔ ∃ K, V.mem K i ∧
    IndexedTag V φ V.omegaTwo book.conditions book.edges it.presentation.carrier B A K z

theorem active_tags (book : ScaleBook it) (φ : Formula) (B A i : V.obj) :
    ∃ L, ActiveTags it book φ B A i L := by
  obtain ⟨Y,pr⟩ := V.cartesian (V.sUnion (V.sUnion B)) it.presentation.carrier
  obtain ⟨L,h⟩ := V.cut (V.power Y) (push V.omegaTwo (push book.conditions
    (push book.edges (push it.presentation.carrier (push B (push A (V.env i)))))))
    (fun s => ∃ K, V.mem K (s 7) ∧
      IndexedTag V φ (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) K (s 0))
    (by repeat' first | apply indexedTagD | apply D.some | apply D.both | apply D.atom)
  refine ⟨L,fun z => ⟨fun m => ((h z).mp m).2,?_⟩⟩
  rintro ⟨K,mk,tag⟩
  exact (h z).mpr ⟨tag.domain pr,K,mk,tag⟩

theorem ActiveTags.bounded {book : ScaleBook it} (tags : ActiveTags it book φ B A i L)
    (mi : V.mem i V.omegaTwo) (mf : V.Map f V.omegaTwo V.omegaTwo)
    (df : ∀ K, V.mem K V.omegaTwo → CoversAssertions it book φ ψ B A X τ K (V.app f K))
    (closed : ClosedMap V f i) (mz : V.mem z L) (mx : V.mem x X) :
    DecidedBy V ψ it.presentation.carrier it.presentation.edges τ z x i := by
  obtain ⟨K,mk,t⟩ := (tags _).mp mz
  have h := V.laws.omegaTwo_spec.1.1.1 _ mi _ mk
  exact (df K h _ _ t mx).enlarge
    ((ord_mem V.laws.omegaTwo_spec.1.1 mi).1 _ (closed _ _ mk (mf.2 _ h).2))

theorem filter_table (P : Presentation O) (ψ : Formula) (τ L X : V.obj)
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G₀ H₁)
    (valid : ∀ p ∈ G₀, O.valid p) :
    ∃ T, ∀ z x, V.mem z L → V.mem x X →
      (W.atPair T (ι z) (ι x) ↔ ∃ p ∈ G₀, Assertion V ψ P.carrier P.edges τ z x p) := by
  obtain ⟨Y,pr⟩ := V.cartesian L X
  obtain ⟨r,h⟩ := V.relate Y P.carrier (push P.carrier (push P.edges (V.env τ)))
    (fun s => ∃ z x, s 0 = V.ordered z x ∧ Assertion V ψ (s 2) (s 3) (s 4) z x (s 1))
    (by repeat' first | apply assertD | apply D.some | apply D.both | apply D.orderedEq)
  change V.Rel Y P.carrier r (fun y p => ∃ z x,
    y = V.ordered z x ∧ Assertion V ψ P.carrier P.edges τ z x p) at h
  obtain ⟨T,hT⟩ := W.cut (ι Y) (push H₁ (W.env (ι r)))
    (fun s => ∃ p, W.mem p (s 1) ∧ W.atPair (s 2) (s 0) p) (by sets16410)
  refine ⟨T,?_⟩
  intro z x mz mx
  have m := (pr _).mpr ⟨z,x,mz,mx,rfl⟩
  unfold IU16410.Sets.atPair
  rw [← bc.ordered,hT]
  constructor
  · rintro ⟨_,y,my,b⟩
    obtain ⟨p,gp,rfl⟩ := (inside _).mp my
    obtain ⟨u,v,e,a⟩ := (h.2 _ _ m ((P.valid _).mpr (valid p gp))).mp ((bc.edge _ _ _).mp b)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact ⟨p,gp,a⟩
  rintro ⟨p,gp,b⟩
  exact ⟨(bc.mem _ _).mpr m,ι p,(inside.read bc p).mpr gp,
    (bc.edge _ _ _).mpr ((h.2 _ _ m ((P.valid _).mpr (valid p gp))).mpr ⟨z,x,rfl,b⟩)⟩

end
end IU11121.Spectra.FreshRows
