import IU11121RowsTapeSuccess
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

theorem Previous.unique (oi : V.Ordinal i) (a : Previous V I i j) (b : Previous V I i k) :
    j = k := by
  rcases oi.2.2 _ _ a.2.1 b.2.1 with e|m|m
  · exact e
  · exact (a.2.2 _ b.1 b.2.1 m).elim
  exact (b.2.2 _ a.1 a.2.1 m).elim

theorem Previous.pending (oi : V.Ordinal i) (pre : Previous V I i j)
    (sys : TrialSystem V K L I h A)
    (zc : InClosure V L S z) (eq : SameBits V (V.app h j) z y)
    (val : TapeValue V G C f j y) (py : Pending V G C I L h f j S y) :
    Pending V G C I L h f i S z := by
  refine ⟨zc,?_⟩
  intro a ma ai
  rcases oi.2.2 _ _ ai pre.2.1 with rfl|aj|ja
  · obtain ⟨_,mh⟩ := sys.masks
    exact ⟨y,_,(mh.2 _ ma).2,val,eq⟩
  · obtain ⟨x,B,ab,t,v⟩ := py.2 _ ma aj
    obtain ⟨_,mh⟩ := sys.masks
    have s := sys.nested.2 _ _ ma pre.1 aj
    rw [map_at mh ab] at s
    exact ⟨x,B,ab,t,fun _ m => (eq _ (s _ m)).trans (v _ m)⟩
  exact (pre.2.2 a ma ai ja).elim

theorem HasRun.lift (run : HasRun V G C K A p j z) (bc : BaseChange V W ι)
    (keep : Keeps V W ι G H₁ C j) (sub : W.sub (ι G) H₁)
    (sys : TrialSystem V K L I h A) (mj : V.mem j I) (mz : V.Map z L V.two) :
    HasRun W H₁ (ι C) (ι K) (ι A) (ι p) (ι j) (ι z) := by
  obtain ⟨U,t,u,F,x,af,a,b,v,m,r⟩ := run
  obtain ⟨_,ma⟩ := sys.views
  rw [← map_at ma a] at r
  have rr := r.lift bc (sys.row _ mj) mz
  rw [map_at ma a] at rr
  exact ⟨_,_,_,_,_,(keep.cut bc).mpr ⟨U,af,rfl⟩,(bc.edge _ _ _).mpr a,
    (bc.edge _ _ _).mpr b,v.lift bc,m.up bc sub,rr⟩

theorem HasRun.agree (run : HasRun V G C K A p j z) (sys : TrialSystem V K L I h A)
    (mj : V.mem j I) (mi : V.mem i I) (ji : V.mem j i)
    (eq : SameBits V (V.app h i) w z) :
    HasRun V G C K A p j w := by
  obtain ⟨U,t,u,F,x,af,a,b,v,m,r⟩ := run
  obtain ⟨_,ma⟩ := sys.views
  refine ⟨U,t,u,F,x,af,a,b,v,m,r.agree eq ?_⟩
  rw [← map_at ma a]
  exact sys.within _ _ mj mi ji

theorem Previous.congr (bc : BaseChange V W ι) (pre : Previous V I i j)
    (oi : V.Ordinal i) (run : HasRun W H₁ T₁ U₃ F₃ Y₃ (ι j) X₃) :
    LastRun W H₁ T₁ U₃ (ι I) F₃ Y₃ (ι i) X₃ := by
  intro a h
  rw [h.unique (bc.ord oi) (bc.predecessor.mpr pre)]
  exact run

end
end IU11121.Spectra.FreshRows
