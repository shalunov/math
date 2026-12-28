import IU11121RowsScoreLink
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

def BitLink (V : ZFCModel.{0}) (N T s k B C j j' i : V.obj) :=
  ∀ v, Child V.toSets .star N T s k v →
    (V.app (V.app v k) i = V.empty → LocalLink V T v (V.app B j) C) ∧
    (V.app (V.app v k) i = V.one → LocalLink V T v (V.app B j') C)

theorem score_pair (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets .star Φ N p T r)
    {k n : Iℕ V} (ms : V.mem s T) (cp : InternalTree.Cell V.toSets p s k.val (n+1).val g P)
    (below : V.mem k.val l) (sp : Space V (V.app N k.val) F)
    (ch : ChildrenAt V .star N T s k.val A)
    (rows : ∀ v, V.mem v A → ScoreRow V .star Φ N p C l v J β.val (V.app H v))
    (top : GreatestRow V .star Φ N p B l s J h (maskFactor k * (number V F * β)))
    (bp : 0 < β) (mj : V.mem j J) (col : MatrixColumn V .star N T A s k.val g H j β.val α)
    (fresh : ∀ x, V.mem x J → ¬V.mem s (V.app B x))
    (su : V.sub u (V.app N k.val)) (mg : V.Map g u V.two)
    (mi : V.mem i (V.app N k.val)) (no : ¬V.mem i u) (mx : V.mem x J) (my : V.mem y J)
    (link : BitLink V N T s k.val B (V.app C j) x y i) :
    2 * (maskFactor k * (α * internalExp 2 (number V g))) ≤
      amountAt V h x + amountAt V h y + 4*(number V F * β) := by
  obtain ⟨f,X,mf,bd,ev,wx,eq⟩ := col
  obtain ⟨a,b,ca,cb,sa,sb,le⟩ := two_output_bits std sc tree ms cp
    (m:=V.empty) (fun _ m => (V.laws.empty_spec _ m).elim) below
    (fresh _ mx) (fresh _ my) sp su mg mi no mf bd wx bp (R:=V.empty)
    (fun _ cv e => column_bound tree ch rows ev mj cv ((link _ cv).1 e))
    (fun _ cv e => column_bound tree ch rows ev mj cv ((link _ cv).2 e))
  rw [eq] at le
  exact le.trans (add_le_add_left (add_le_add (top.2 _ mx a ca sa) (top.2 _ my b cb sb)) _)

def MaskInputs (V : ZFCModel.{0}) (N k J d B C T s : V.obj) (pt : V.obj → V.obj) :=
  FlipPair V J d ∧
    (∀ j, V.mem j J → V.mem (pt j) (V.app N k) ∧
      (BitLink V N T s k B (V.app C j) j (V.app d j) (pt j) ∨
       BitLink V N T s k B (V.app C j) (V.app d j) j (pt j))) ∧
    ∀ u, V.sub u (V.app N k) → ∃ E,
      (∀ j, V.mem j E ↔ V.mem j J ∧ V.mem (pt j) u) ∧
      number V (V.app N k) * number V E ≤ number V u * number V J

theorem sparse_exception (sc : Scale V.toSets Φ N)
    {k n : Iℕ V} (cr : Creature V.toSets .star Φ N k.val n.val g P)
    (su : V.sub u (V.app N k.val)) (mg : V.Map g u V.two)
    (freq : number V (V.app N k.val) * number V E ≤ number V u * number V J) :
    maskFactor k * number V E ≤ number V J := by
  have fm := finite_num V (sc.2.1.2 _ k.num).1
  have b := sparse_mask sc cr
  rw [(size_of_map mg (fin_sub fm su)).2] at b
  obtain ⟨_,_,_,_,_,_,_,nn,_⟩ := sc.2.2 _ k.num
  have np := (number_pos fm).mpr ⟨_,nn⟩
  apply cancel_pos_left _ np
  calc
    _ = maskFactor k * (number V (V.app N k.val) * number V E) := by ring
    _ ≤ maskFactor k * (number V u * number V J) := mul_le_mul_of_nonneg_left freq (ProductSpace.N.nonneg _)
    _ = (maskFactor k * number V u) * number V J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (ProductSpace.N.nonneg _)

end
end IU11121.Spectra.FreshRows
