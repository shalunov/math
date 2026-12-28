import IU11121RowsMoveHistory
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

theorem stage_name_limits (d : MeasuredIteration V Z J) (mi : V.mem i J)
    (P : Presentation (d.stages i).forcing)
    (comp : CompactName V P.carrier (d.stages i).carrier q) :
    V.mem q d.names ∧ ∀ j, V.mem j J → V.mem i j → ∀ H B c e a b,
      V.atPair d.history j (stageRecord V H B c e a b) → V.mem q B := by
  obtain ⟨H,B,c,e,a,b,row⟩ := d.run.records i mi
  obtain ⟨P',read⟩ := d.read i mi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := read _ _ _ _ _ _ row
  have hc : P.carrier = P'.carrier := V.laws.ext _ _ fun t =>
    (P.valid _).trans (P'.valid _).symm
  rw [hc] at comp
  exact ⟨comp.fits d.room row,fun _ mj ij _ _ _ _ _ _ m => comp.later d.run row mj ij m⟩

structure Enacted (d : MeasuredIteration V Z J) (I p f s : V.obj) : Prop where
  support : Supported V J s
  domain : ∀ i, Dom V.toSets s i ↔ Dom V.toSets p i
  old : ∀ i, ¬ V.mem i I → ∀ a, V.atPair s i a ↔ V.atPair p i a
  active : ∀ i q w, V.mem i I → V.atPair f i (V.ordered q w) → V.atPair s i q

theorem Moves.compact (moves : Moves book φ I p X f) (hp : D₀.order.valid p)
    (mi : V.mem i J) (m : V.mem i I) (e : V.atPair f i (V.ordered q w)) :
    CompactName V (book.table.code i mi).carrier (D₀.stages i).carrier q := by
  obtain ⟨u,pu⟩ := prefix_exists V p i
  obtain ⟨h,ph⟩ := prefix_exists V f i
  obtain ⟨q',w',k,comp,_⟩ := moves.read hp mi m ph pu
  obtain ⟨_,mf⟩ := moves.1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((map_at mf k).symm.trans (map_at mf e))
  exact comp

theorem Moves.enact (moves : Moves book φ I p X f) (hp : D₀.order.valid p)
    (dom : ∀ i, V.mem i I → Dom V.toSets p i) :
    ∃ s, Enacted D₀ I p f s := by
  obtain ⟨A,B,aj,sm,mp⟩ := (show Supported V J p from hp.1.1)
  obtain ⟨R,rr⟩ := V.relate A D₀.names (push I (push p (V.env f)))
    (fun z => (V.mem (z 0) (z 2) → ∃ w, V.atPair (z 4) (z 0) (V.ordered (z 1) w)) ∧
      (¬ V.mem (z 0) (z 2) → V.atPair (z 3) (z 0) (z 1))) (by repeat' first | apply D.both | apply D.atom | apply D.atPair | apply liftatPair | apply D.neg | apply D.imp | apply D.some | apply tIndex | apply tOrdered)
  change V.Rel A D₀.names R (fun i q => (V.mem i I → ∃ w, V.atPair f i (V.ordered q w)) ∧
    (¬ V.mem i I → V.atPair p i q)) at rr
  obtain ⟨s,ms,ev⟩ := select rr (by
    intro i mi
    by_cases m : V.mem i I
    · obtain ⟨u,pu⟩ := prefix_exists V p i
      obtain ⟨h,ph⟩ := prefix_exists V f i
      obtain ⟨q,w,e,comp,_⟩ := moves.read hp (aj _ mi) m ph pu
      exact ⟨q,(stage_name_limits D₀ (aj _ mi) _ comp).1,fun _ => ⟨w,e⟩,fun n => (n m).elim⟩
    have e := (mp.2 _ mi).2
    exact ⟨_,hp.2 _ _ e,fun n => (m n).elim,fun _ => e⟩)
  refine ⟨s,⟨A,_,aj,sm,ms⟩,fun i => ⟨fun ⟨_,k⟩ => ⟨_,(mp.2 _ (pair_domain ms k).1).2⟩,
    fun ⟨_,k⟩ => ⟨_,(ms.2 _ (pair_domain mp k).1).2⟩⟩,?_,?_⟩
  · intro i no a
    constructor
    · intro e
      rw [← map_at ms e]
      exact (ev _ (pair_domain ms e).1).2 no
    intro e
    have m := (pair_domain mp e).1
    rw [← map_at mp e,map_at mp ((ev _ m).2 no)]
    exact (ms.2 _ m).2
  intro i q w m e
  obtain ⟨_,k⟩ := dom _ m
  have a := (pair_domain mp k).1
  obtain ⟨_,u⟩ := (ev _ a).1 m
  obtain ⟨_,mf⟩ := moves.1
  have eq := (ordered_inj (M:=V) ((map_at mf u).symm.trans (map_at mf e))).1
  rw [← eq]
  exact (ms.2 _ a).2

end
end IU11121.Spectra.FreshRows
