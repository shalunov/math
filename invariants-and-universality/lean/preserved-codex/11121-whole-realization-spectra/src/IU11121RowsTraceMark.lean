import IU11121RowsTraceMass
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

variable {b' c' g' μ' Y' : W.obj}

def MarkedWord (V : ZFCModel.{0}) (h a v : V.obj) :=
  ∃ k, V.atPair h v k ∧ V.atPair a k V.empty

def Marks (V : ZFCModel.{0}) (h a T : V.obj) :=
  ∀ v, MarkedWord V h a v ↔ V.mem v T

theorem mark_words (mh : V.Map h U V.omega) (inj : V.InjOn h U) (sub : V.sub T U) :
    ∃ a, V.Map a V.omega V.two ∧ Marks V h a T := by
  obtain ⟨r,hr⟩ := V.relate V.omega V.two (push V.empty (push T (V.env h)))
    (fun s => s 1 = s 2 ↔ ∃ v, V.mem v (s 3) ∧ V.atPair (s 4) v (s 0)) (by sets16410)
  change V.Rel V.omega V.two r (fun k t => t = V.empty ↔
    ∃ v, V.mem v T ∧ V.atPair h v k) at hr
  obtain ⟨a,ma,ev⟩ := select hr (by
    intro k _
    by_cases yes : ∃ v, V.mem v T ∧ V.atPair h v k
    · exact ⟨_,(two_iff V.laws _).mpr (.inl rfl),iff_of_true rfl yes⟩
    exact ⟨_,(two_iff V.laws _).mpr (.inr rfl),iff_of_false (one_ne V.laws) yes⟩)
  refine ⟨a,ma,?_⟩
  intro v
  constructor
  · rintro ⟨k,p,q⟩
    obtain ⟨u,m,t⟩ := (ev _ (pair_domain mh p).2).mp (map_at ma q)
    exact (inj v u (pair_domain mh p).1 (sub _ m) ((map_at mh p).trans (map_at mh t).symm)).symm ▸ m
  intro m
  obtain ⟨k,t⟩ := mh.2 _ (sub _ m)
  have e := (ev _ k).mpr ⟨v,m,t⟩
  exact ⟨_,t,e ▸ (ma.2 _ k).2⟩

theorem Marks.lift (ma : Marks V h a T) (bc : BaseChange V W ι) :
    Marks W (ι h) (ι a) (ι T) := by
  intro u
  constructor
  · rintro ⟨k,p,q⟩
    obtain ⟨v,l,t,rfl,rfl⟩ := bc.entry p
    rw [← bc.empty] at q
    exact (bc.mem _ _).mpr ((ma _).mp ⟨l,t,(bc.edge _ _ _).mp q⟩)
  intro m
  obtain ⟨v,mv,rfl⟩ := (bc.members _ _).mp m
  obtain ⟨k,p,q⟩ := (ma _).mpr mv
  exact ⟨_,(bc.edge _ _ _).mpr p,bc.empty ▸ (bc.edge _ _ _).mpr q⟩

theorem FrequentTrace.down (bc : BaseChange V W ι) (br : FrequentTrace W (ι T) (ι w)) :
    FrequentTrace V T w := by
  intro i mi
  obtain ⟨j,v,mj,ij,mv,vm,vw⟩ := br _ ((bc.nat _).mpr mi)
  obtain ⟨n,mn,rfl⟩ := bc.naturals mj
  obtain ⟨t,mt,rfl⟩ := (bc.members _ _).mp mv
  rw [← bc.two] at vm
  exact ⟨n,t,mn,(bc.sub _ _).mp ij,mt,bc.down_map vm,(bc.sub _ _).mp vw⟩

def MarkedPath (V : ZFCModel.{0}) (h a w : V.obj) :=
  ∀ i, V.mem i V.omega → ∃ j v, V.mem j V.omega ∧ V.sub i j ∧
    MarkedWord V h a v ∧ V.Map v j V.two ∧ V.sub v w

theorem mark_pathD (_std : StandardApp V) (h a w : Nat) :
    V.D (fun s => MarkedPath V (s h) (s a) (s w)) := by
  unfold MarkedPath MarkedWord; solveTree11121 _std

theorem Marks.path (ma : Marks V h a T) (w) :
    MarkedPath V h a w ↔ FrequentTrace V T w := by
  unfold MarkedPath FrequentTrace
  simp only [show ∀ v, MarkedWord V h a v ↔ V.mem v T from ma]

end
end IU11121.Spectra.FreshRows
