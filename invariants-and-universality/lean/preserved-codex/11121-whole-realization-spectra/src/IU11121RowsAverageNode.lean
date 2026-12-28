import IU11121RowsScorePair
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def StepLinks (V : ZFCModel.{0}) (κ : Measured.Kind) (N k T s B C J : V.obj) :=
  (∀ j, V.mem j J → ¬V.mem s (V.app B j)) ∧
  ((∀ j, V.mem j J → ∀ v, Child V.toSets κ N T s k v →
      LocalLink V T v (V.app B j) (V.app C j)) ∨
    (κ = .star ∧ ∃ d pt, MaskInputs V N k J d B C T s pt))

theorem node_average (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k n a e : Iℕ V} (ms : V.mem s T) (cp : InternalTree.Cell V.toSets p s k.val (n+1).val g P)
    (below : V.mem k.val l) (sp : Space V (arity V.toSets κ N k.val) F)
    (ch : ChildrenAt V κ N T s k.val A) (fa : FiniteSet V A)
    (mf : V.Map f T V.omega) (bd : ∀ v, V.mem v T → V.sub (V.app f v) α.val)
    (old : LocalBound V.toSets κ N T f s k.val g)
    (fj : FiniteSet V J) (bp : 0 < β) (mh : V.Map H A Z)
    (rows : ∀ v, V.mem v A → ScoreRow V κ Φ N p C l v J β.val (V.app H v))
    (avg : ∀ v, V.mem v A → number V J * (amountAt V f v*a) ≤
      unitTotal V J (V.app H v) + number V J * e)
    (links : StepLinks V κ N k.val T s B C J) :
    ∃ h, ScoreRow V κ Φ N p B l s J (maskFactor k * (number V F * β)).val h ∧
      number V J * (amountAt V f s * (maskFactor k * (number V F * a))) ≤
        unitTotal V J h + number V J * nextError k (number V F) β e := by
  obtain ⟨nd,cr,pos⟩ := cell_data tree ms cp
  obtain ⟨c,t,tc,lb,col⟩ := node_matrix std sc (k:=k) nd cr pos ch fa sp ms mf bd old fj mh
    (fun _ x => (rows _ x).1) (β:=β) (fun _ x _ y => ((rows _ x).2 _ y).1) avg
  obtain ⟨h,top⟩ := largest_score std κ Φ N p B l s J (maskFactor k * (number V F * β))
  refine ⟨h,top.1,average_step lb ?_⟩
  have th := (unit_tally fj top.1.1).1
  obtain ⟨fresh,plain|⟨rfl,d,pt,flip,pair,dist⟩⟩ := links
  · have u := tally_scale tc (internalExp 2 (number V g)*maskFactor k)
    have v := tally_add th (tally_const fj (4*(number V F*β)))
    rw [show maskFactor k * (t*internalExp 2 (number V g)) =
      t*(internalExp 2 (number V g)*maskFactor k) by ring]
    apply tally_le u v
    intro j mj
    have le := score_plain std sc tree ms cp below sp ch rows top bp mj
      (col _ mj).2 (fresh _ mj) (plain _ mj)
    calc
      _ = maskFactor k * (c j * internalExp 2 (number V g)) := by ring
      _ ≤ _ := le
      _ ≤ _ := (le_add_of_nonneg_right
        (ProductSpace.N.nonneg (2*(number V F*β)))).trans_eq (by ring)
  obtain ⟨u,su,mg⟩ := cr.2.2.1
  obtain ⟨E,rd,fr⟩ := dist _ su
  have small := sparse_exception sc (k:=k) (n:=n+1) cr su mg fr
  apply average_loss fj flip (fun _ m => ((rd _).mp m).1) small tc th (fun _ v => (col _ v).1)
  intro j mj no
  obtain ⟨mi,link⟩ := pair _ mj
  have unused : ¬ V.mem (pt j) u := fun m => no ((rd _).mpr ⟨mj,m⟩)
  have mx := (flip.1.2 _ mj).1
  rcases link with left|right
  · exact score_pair std sc tree ms cp below sp ch rows top bp mj (col _ mj).2 fresh
      su mg mi unused mj mx left
  rw [add_comm (amountAt V h j)]
  exact score_pair std sc tree ms cp below sp ch rows top bp mj (col _ mj).2 fresh
    su mg mi unused mx mj right

end
end IU11121.Spectra.FreshRows
