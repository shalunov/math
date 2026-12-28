import IU11121RowsTrialShield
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

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

theorem BaseChange.cell_walk (bc : BaseChange V W ι) :
    CellWalk W (ι u) (ι t) (ι s) H₁ ↔ ∀ i j b, CellRequires V u s i j b →
      ∃ l, V.atPair t (V.ordered i j) l ∧ W.atPair H₁ (ι l) (ι b) := by
  constructor
  · intro h i j b req
    obtain ⟨a,n,g,P,y,rfl,sub,sy,yj,miss⟩ := req
    obtain ⟨l,k,r⟩ := h (ι i) (ι j) (ι b) ⟨ι a,ι n,ι g,ι P,ι y,
      by rw [bc.ordered,bc.ordered,bc.ordered,bc.ordered],(bc.sub _ _).mpr sub,
      (bc.edge _ _ _).mpr sy,(bc.edge _ _ _).mpr yj,fun z => miss ((bc.edge _ _ _).mp z)⟩
    rw [← bc.ordered] at k
    obtain ⟨x,l,e,eq,rfl⟩ := bc.entry k
    obtain rfl := bc.inject eq
    exact ⟨l,e,r⟩
  intro h i j b req
  obtain ⟨a,n,g,P,y,eq,sub,sy,yj,miss⟩ := req
  obtain ⟨a,v,rfl,rfl,r⟩ := bc.unpair eq
  obtain ⟨i,v,rfl,rfl,r'⟩ := bc.unpair r
  obtain ⟨n,v,rfl,rfl,r''⟩ := bc.unpair r'
  obtain ⟨g,P,rfl,rfl,rfl⟩ := bc.unpair r''
  obtain ⟨x,y,e,ei,rfl⟩ := bc.entry sy
  obtain rfl := (bc.inject ei).symm
  obtain ⟨j,b,m,rfl,rfl⟩ := bc.entry yj
  obtain ⟨l,k,d⟩ := h i j b ⟨a,n,g,P,y,rfl,(bc.sub _ _).mp sub,e,m,
    fun z => miss ((bc.edge _ _ _).mpr z)⟩
  rw [← bc.ordered]
  exact ⟨ι l,(bc.edge _ _ _).mpr k,d⟩

theorem WindowPoint.cell (pt : WindowPoint V W ι J H H₁)
    (mt : V.Map t K J) (pr : V.Product J V.two L) :
    CellWalk W (ι u) (ι t) (ι s) H₁ ↔ PossibleWalk V u t s ∧
      ∀ e, V.mem e L → Demand V u t s e → W.mem (ι e) H₁ := by
  rw [pt.bc.cell_walk]
  constructor
  · intro h
    constructor
    · intro i j b k
      obtain ⟨l,a,d⟩ := h i j b k
      have mb := (pair_domain pt.value d).2
      rw [← pt.bc.two] at mb
      exact ⟨(pt.bc.mem _ _).mp mb,l,a⟩
    rintro _ _ ⟨i,j,b,l,k,a,rfl⟩
    obtain ⟨r,h',d⟩ := h i j b k
    rw [pt.bc.ordered,← map_at mt a,map_at mt h']
    exact d
  rintro ⟨ok,r⟩ i j b k
  obtain ⟨mb,l,a⟩ := ok i j b k
  have e := r _ ((pr _).mpr ⟨_,_,(pair_domain mt a).2,mb,rfl⟩) ⟨i,j,b,l,k,a,rfl⟩
  rw [pt.bc.ordered] at e
  exact ⟨l,a,e⟩

theorem WindowPoint.edge (pt : WindowPoint V W ι J H H₁)
    (mi : V.mem i J) (a : V.obj) :
    ReadsAt pt (fun z => V.atPair z i a) (W.atPair H₁ (ι i) (ι a)) := by
  refine ⟨⟨_,Forcing.finite_singleton V.laws mi,?_⟩,pt.bit mi a⟩
  intro r t mr mt k
  have eq := k _ ((singleton_iff V.laws _ _).mpr rfl)
  constructor
  · intro e
    rw [map_at (pt.bits _ mr) e] at eq
    exact eq.symm ▸ ((pt.bits _ mt).2 _ mi).2
  intro e
  rw [map_at (pt.bits _ mt) e] at eq
  exact eq ▸ ((pt.bits _ mr).2 _ mi).2

theorem ReadContext.cell (ctx : ReadContext pt X b c g μ)
    (mt : V.Map t K J) (w : OnWindow V J H (CellWalk V u t s)) :
    ReadsAt pt (CellWalk V u t s) (CellWalk W (ι u) (ι t) (ι s) H₁) := by
  obtain ⟨L,pr⟩ := V.cartesian J V.two
  have h (z) (m : V.mem z H) := cell_requires_bits (c:=u) (s:=s) mt (pt.bits _ m) pr
  by_cases ok : PossibleWalk V u t s
  · have q : Question V X L (fun e z => Demand V u t s e → V.mem e z) :=
      V.relate L X (push u (push t (V.env s)))
        (fun v => Demand V (v 2) (v 3) (v 4) (v 0) → V.mem (v 0) (v 1))
        (by unfold Demand CellRequires; solveTree11121 ctx.std)
    have win := w.congr fun z m => (h z m).trans (and_iff_right ok)
    refine (ctx.all (r₃:=fun e => Demand V u t s e → W.mem (ι e) H₁) q win ?_).congr
      (fun z m => ((h z m).trans (and_iff_right ok)).symm)
      ((pt.cell mt pr).trans (and_iff_right ok)).symm
    intro e me
    obtain ⟨i,a,mi,_,rfl⟩ := (pr _).mp me
    rw [pt.bc.ordered]
    exact (ReadsAt.const pt _).imp (pt.edge mi a)
  exact (ReadsAt.const pt False).congr
    (fun _ m => iff_of_false id (fun k => ok (((h _ m).mp k).1)))
    (iff_of_false id (fun k => ok (((pt.cell mt pr).mp k).1)))

end
end IU11121.Spectra.FreshRows
