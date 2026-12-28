import IU11121RowsTapeChain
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
variable {R : V.obj} {side : Bool}

theorem capacity_sum {x y d h b t z : Iℕ V}
    (total : Tally V A (amountAt V f) x) (scores : Tally V A (amountAt V u) t)
    (dp : 0 < d) (lower : d*z ≤ t*h)
    (copies : ∀ v, V.mem v A → amountAt V g v * d = y*h)
    (estimate : ∀ v, V.mem v A → amountAt V g v * amountAt V u v ≤ amountAt V f v * b) :
    y*z ≤ x*b := by
  apply cancel_pos_left _ dp
  calc
    _ = y*(d*z) := by ring
    _ ≤ y*(t*h) := mul_le_mul_of_nonneg_left lower (ProductSpace.N.nonneg _)
    _ = t*(y*h) := by ring
    _ ≤ x*(b*d) := by
      apply tally_le (tally_scale scores (y*h)) (tally_scale total (b*d))
      intro v m
      calc
        _ = amountAt V g v * amountAt V u v * d := by rw [← copies _ m];ring
        _ ≤ amountAt V f v * b * d :=
          mul_le_mul_of_nonneg_right (estimate _ m) (ProductSpace.N.nonneg _)
        _ = _ := by ring
    _ = _ := by ring

def SupportsWeight (V : ZFCModel.{0}) (κ : Measured.Kind) (N T f g u b k : V.obj) :=
  ∀ s, V.mem s T → Node V.toSets κ N s k → ∃ x y t z w, V.atPair f s x ∧
    V.atPair g s y ∧ V.atPair u s t ∧ NatMul V.toSets y t z ∧ NatMul V.toSets x b w ∧ V.sub z w

theorem supportsWeightD (std : StandardApp V) (κ : Measured.Kind)
    (N T f g u b k : Nat) :
    V.D (fun z => SupportsWeight V κ (z N) (z T) (z f) (z g) (z u) (z b) (z k)) := by
  unfold SupportsWeight
  repeat' first | apply codeNode std | apply codeNatMul | apply D.every | apply D.imp |
    apply D.some | apply D.atPair | apply D.both | apply D.atom

theorem supports_iff (ct : AmbientCount V κ N p T B f g l)
    (tr : Truncation V κ N p T u b l) :
    SupportsWeight V κ N T f g u b k ↔
      ∀ s, V.mem s T → Node V.toSets κ N s k →
        amountAt V g s * amountAt V u s ≤ amountAt V f s * number V b := by
  constructor
  · intro h s ms nd
    obtain ⟨x,y,t,z,w,hx,hy,ht,r,q,le⟩ := h _ ms nd
    rw [← map_at ct.all hy,← map_at tr.1 ht,← num_recover (ct.all.2 _ ms).1,
      ← num_recover (tr.1.2 _ ms).1,mul_iff] at r
    rw [← map_at ct.good hx,← num_recover (ct.good.2 _ ms).1,← num_recover tr.2.1,mul_iff] at q
    subst z w
    exact le
  intro h s ms nd
  refine ⟨_,_,_,(amountAt V g s*amountAt V u s).val,(amountAt V f s*number V b).val,
    (ct.good.2 _ ms).2,(ct.all.2 _ ms).2,(tr.1.2 _ ms).2,?_,?_,h s ms nd⟩
  · rw [← num_recover (ct.all.2 _ ms).1,← num_recover (tr.1.2 _ ms).1]
    exact mul_iff.mpr rfl
  rw [← num_recover (ct.good.2 _ ms).1,← num_recover tr.2.1,number_val]
  exact mul_iff.mpr rfl

theorem capacity_prev (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ct : AmbientCount V κ N p T B f g l)
    (tr : Truncation V κ N p T u b l)
    {k : Iℕ V} (below : V.mem k.val l)
    (ih : SupportsWeight V κ N T f g u b (k+1).val) :
    SupportsWeight V κ N T f g u b k.val := by
  apply (supports_iff ct tr).mpr
  intro s ms nd
  obtain ⟨_,_,j,n,d,D,cell,nj,cr,pos⟩ := tree.2.2 _ ms
  obtain rfl := node_level nj nd
  obtain ⟨F,sp⟩ := V.map_space (arity V.toSets κ N k.val) V.two
  obtain ⟨A,ch,fa⟩ := child_set std sc nd pos
  obtain ⟨total,copies⟩ := ct.count _ _ _ _ _ _ _ ms cell below ch sp
  obtain ⟨X,t,wx,fx,scores,eq,_⟩ := child_totals std sc nd cr pos ch fa tr.1
    (β:=⟨b,tr.2.1⟩) tr.2.2.2.1 sp
  have lo := (local_equivalence std sc nd wx fx (finite_num V (tr.1.2 _ ms).1)
    tr.2.2.2.1 sp).mp (tr.2.2.2.2 _ _ _ _ _ ms cell below) _ (mask_self sc (k:=k) cr)
  rw [eq] at lo
  refine capacity_sum total scores (space_pos (finite_num V (arity_number sc κ nd.1)) sp)
    lo copies ?_
  intro v mv
  have cv := (ch _).mp mv
  exact (supports_iff ct tr).mp ih _ cv.1 (by rw [next_val];exact cv.2.1)

end
end IU11121.Spectra.FreshRows
