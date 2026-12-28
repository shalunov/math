import IU11121RowsLiftUnique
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

theorem EmbeddedStep.into (s : EmbeddedStep D₀ G₀ gen i κ) (mi : V.mem i J)
    (book : ScaleBook D₀) (bc : BaseChange V W ι)
    (view : Visible D₀ G₀ i G') (inside : ContainsFilter V W ι G' H₁) :
    ∃ b : (extension s.tree s.coordinate).obj → W.obj,
      BaseChange (extension s.tree s.coordinate) W b ∧
      ∀ x, b (check s.tree s.coordinate (check s.stage s.pref x)) = ι x := by
  let M := extension s.stage s.pref
  obtain ⟨T,st⟩ := locate_filter mi book bc H₁
  have memT := (view.filter gen mi book bc inside).mp st
  obtain ⟨j,pc,hj,ev⟩ := evaluation_lift s.stage s.pref bc memT
  let E := s.pref.name (D₀.stages i).relation
  obtain ⟨U,rd⟩ := W.cut (j s.tree.carrier) (push H₁ (push (ι i) (push T (W.env (j E)))))
    (fun z => ∃ p x v, W.mem p (z 1) ∧ W.atPair p (z 2) x ∧
      Valued W (z 3) x v ∧ W.atPair (z 4) v (z 0))
    (by unfold Valued ValuationTable;sets16410)
  have coord : ContainsFilter M W j (CoordinateFilter D₀ G₀ i s.pref) U := by
    intro z
    constructor
    · intro mz
      obtain ⟨ma,p,x,v,mp,px,vx,b⟩ := (rd _).mp mz
      obtain ⟨q,mq,rfl⟩ := (inside _).mp mp
      obtain ⟨w,mw,rfl⟩ := (pc.members _ _).mp ma
      obtain ⟨k,y,t,ik,rfl⟩ := bc.entry (x:=q) px
      have ki := bc.inject ik
      subst k
      have sp : Supported V J q := (gen.valid _ (view.sub mq)).1.1
      have eq : j (s.pref.name (V.app q i)) = v := by
        rw [sp.eval t,ev]
        exact (evaluated _ _ _).unique vx
      refine ⟨w,⟨q,view.sub mq,⟨y,t⟩,(edge_equiv M E _ w).mpr ?_⟩,rfl⟩
      exact (pc.edge _ _ _).mp (eq.symm ▸ b)
    rintro ⟨w,mw,rfl⟩
    have car := (s.tree.valid _).mpr (s.coordinate.valid _ mw)
    obtain ⟨p,mp,dom,edge⟩ := mw
    obtain ⟨q,mq,row⟩ := view.rows _ mp dom
    refine (rd _).mpr ⟨(pc.mem _ _).mpr car,_,_,_,(inside.read bc _).mpr mq,
      (bc.edge _ _ _).mpr row,evaluated _ _ _,?_⟩
    have b := (pc.edge _ _ _).mpr ((edge_equiv M E _ w).mp edge)
    exact (ev (V.app p i)) ▸ b
  obtain ⟨b,hb,k,_⟩ := evaluation_lift s.tree s.coordinate pc coord
  exact ⟨b,hb,fun x => (k _).trans (hj x)⟩

end
end IU11121.Spectra.FreshRows
