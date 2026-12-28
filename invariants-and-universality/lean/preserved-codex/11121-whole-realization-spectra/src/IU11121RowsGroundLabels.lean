import IU11121RowsRefineLabel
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

def SeparatedStems (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ a b, V.mem a X → V.mem b X → a ≠ b → StemClash V a b

def LocalLabels (P : Presentation O) (κ : Measured.Kind) (v x y q T k X F : V.obj) :=
  ∀ G (g : Generic O G), v ∈ G → LevelLabels (extension P g) κ
    (g.name x) (g.name y) (g.name q) (g.name T) (check P g k) (check P g X) (check P g F)

theorem labels_nearby (P : Presentation O) (g : Generic O G₀)
    (h : LevelLabels (extension P g) κ (g.name x) (g.name y) (g.name q) (g.name T)
      (check P g k) (check P g X) (check P g F)) :
    ∃ v ∈ G₀, LocalLabels P κ v x y q T k X F := by
  obtain ⟨a,ca⟩ := labels_total V P.carrier k
  obtain ⟨b,cb⟩ := labels_total V P.carrier X
  obtain ⟨c,cc⟩ := labels_total V P.carrier F
  let e := push x (push y (push q (push T (push a (push b (V.env c))))))
  obtain ⟨φ,code⟩ := UniversalCode.levelLabelsC κ 0 1 2 3 4 5 6
  rw [check_eq P g ca,check_eq P g cb,check_eq P g cc] at h
  obtain ⟨v,vg,t⟩ := (g.truth e φ).mp ((code _ (normalized P g) (g.name ∘ e)).mpr h)
  refine ⟨v,vg,?_⟩
  intro G l vg'
  rw [check_eq P l ca,check_eq P l cb,check_eq P l cc]
  exact (code _ (normalized P l) (l.name ∘ e)).mp ((l.truth e φ).mpr ⟨v,vg',t⟩)

theorem ground_labels (P : Presentation O) (g : Generic O G₀)
    (valid : ∀ w, V.mem w D → Supported V J w) (alph : StemAlphabet V A)
    (sc : Scale (extension P g).toSets (g.name x) (g.name y))
    (tag : TaggedColumn V P.carrier i D T) (col : ProjectedColumn V D i U)
    (rd : TreeReads (extension P g) κ (g.name x) (g.name y) (g.name q) (g.name U)) :
    ∃ k X F v, V.mem k V.omega ∧ V.sub X A ∧ FiniteSet V X ∧ V.Map F X D ∧
      SeparatedStems V X ∧ v ∈ G₀ ∧ LocalLabels P κ v x y q T k X F := by
  obtain ⟨k,X,F,fin,m,labels⟩ := rd.labels (normalized P g) sc
    (fun b mb => (tag.projects P g valid col b).mp mb)
  have bc := ground_change P g
  obtain ⟨l,ml,rfl⟩ := bc.naturals labels.1
  have sub : (extension P g).sub X (check P g A) := by
    obtain ⟨_,_,_,_,_,_,e⟩ := labels.2.1
    exact fun s ms => alph.2 _ _ bc κ _ _ _ _ sc ((e s).mp ms).2
  obtain ⟨Y,sy,rfl⟩ := bc.finite_sub sub fin
  obtain ⟨B,mb,rfl⟩ := bc.finite_map fin m
  obtain ⟨v,gv,t⟩ := labels_nearby P g labels
  exact ⟨l,Y,B,v,ml,sy,bc.reflect_finite fin,mb,
    fun a b ma h ne => StemClash.down bc
      (labels.distinct sc ((bc.mem _ _).mpr ma) ((bc.mem _ _).mpr h)
        (fun z => ne (bc.inject z))),gv,t⟩

end
end IU11121.Spectra.FreshRows
