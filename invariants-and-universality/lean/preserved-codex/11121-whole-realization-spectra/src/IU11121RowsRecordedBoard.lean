import IU11121RowsVisible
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

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

theorem RootValue.down (bc : BaseChange V W ι) (rv : RootValue W (ι q) (ι k) x₁) :
    ∃ y, RootValue V q k y ∧ ι y = x₁ := by
  obtain ⟨r,⟨⟨v,e⟩,min⟩,ry⟩ := rv
  obtain ⟨s,z,k₀,rfl,rfl⟩ := bc.entry e
  obtain ⟨j,y,sy,ej,ey⟩ := bc.entry ry
  obtain rfl := bc.inject ej
  exact ⟨y,⟨s,⟨⟨z,k₀⟩,fun _ _ a => (bc.sub _ _).mp (min _ _ ((bc.edge _ _ _).mpr a))⟩,sy⟩,ey⟩

def RootSeen (V : ZFCModel.{0}) (G U i k y : V.obj) :=
  ∃ p x q, V.mem p G ∧ V.atPair p i x ∧ Valued V U x q ∧ RootValue V q k y

theorem rootSeenD (V : ZFCModel.{0}) (G U i k y : ℕ) :
    V.D (fun z => RootSeen V (z G) (z U) (z i) (z k) (z y)) := by
  unfold RootSeen RootValue LeastNode
  repeat' first | apply dValued | apply D.atPair | apply D.sub | apply D.atom |
    apply D.imp | apply D.every | apply D.both | apply D.some

theorem board_exists (V : ZFCModel.{0}) (G U i B : V.obj)
    (roots : ∀ k, V.mem k V.omega → ∃ y, V.mem y B ∧ RootSeen V G U i k y) :
    ∃ F, Board V G U i F := by
  obtain ⟨R,rr⟩ := V.relate V.omega B (push G (push U (V.env i)))
    (fun z => RootSeen V (z 2) (z 3) (z 4) (z 0) (z 1)) (by apply rootSeenD)
  change V.Rel V.omega B R (RootSeen V G U i) at rr
  obtain ⟨F,mf,ev⟩ := select rr roots
  refine ⟨F,⟨B,mf⟩,?_⟩
  intro k mk
  obtain ⟨p,x,q,mp,e,l,r⟩ := ev _ mk
  exact ⟨p,x,q,_,mp,e,l,r,(mf.2 _ mk).2⟩

theorem Visible.matrix (gen : Generic D₀.order G₀)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (P : Presentation (D₀.stages i).forcing) (view : Visible D₀ G₀ i G')
    (bc : BaseChange V W ι) (inside : ContainsFilter V W ι G' H₁)
    {j : (extension P g).obj → W.obj} (pc : BaseChange (extension P g) W j)
    (ev : ∀ x, j (g.name x) = evaluate W U₃ (ι x))
    (bd : Board W H₁ U₃ (ι i) F₃) :
    GenericMatrix (extension P g) (CoordinateFilter D₀ G₀ i g) W j F₃ := by
  obtain ⟨⟨A,mf⟩,read⟩ := bd
  refine ⟨⟨A,mf⟩,?_⟩
  intro k mk
  have m := (pc.nat _).mpr mk
  obtain ⟨p,x,q,y,mp,e,l,rv,kf⟩ := read _ m
  obtain ⟨p,mg,rfl⟩ := (inside _).mp mp
  obtain ⟨u,x,atx,t,rfl⟩ := bc.entry e
  have eq := bc.inject t
  subst u
  rw [l.unique (evaluated _ _ _),← ev] at rv
  obtain ⟨v,r,rfl⟩ := RootValue.down pc rv
  have pg := view.sub mg
  have sp : Supported V J p := (gen.valid _ pg).1.1
  have dom : Dom V.toSets p i := ⟨x,atx⟩
  refine ⟨g.name x,⟨p,pg,dom,?_⟩,v,r,map_at mf kf⟩
  rw [← sp.eval atx]
  exact (D₀.stages i).reflexive _ g _ (coordinate_value gen (sp.dom dom) g pg dom)

end
end IU11121.Spectra.FreshRows
