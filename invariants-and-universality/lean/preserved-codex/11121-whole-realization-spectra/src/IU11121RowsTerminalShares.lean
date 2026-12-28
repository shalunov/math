import IU11121RowsLevelWeights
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

theorem attain_smaller (ms : V.mem s T) (bp : 0 < β) (le : γ*β ≤ α*δ)
    (h : Attains V κ N p T s α.val β.val l) : Attains V κ N p T s γ.val δ.val l := by
  obtain ⟨f,b,tr,bd⟩ := (attain_read ms).mp h
  refine (attain_read ms).mpr ⟨f,b,tr,cancel_pos_left ?_ bp⟩
  calc
    _ = γ*β*number V b := by ring
    _ ≤ α*δ*number V b := mul_le_mul_of_nonneg_right le (ProductSpace.N.nonneg _)
    _ = δ * (α*number V b) := by ring
    _ ≤ δ * (β*number V (V.app f s)) := mul_le_mul_of_nonneg_left bd (ProductSpace.N.nonneg _)
    _ = _ := by ring

theorem sustain_smaller (ms : V.mem s T) (bp : 0 < β) (le : γ*β ≤ α*δ)
    (h : Sustains V κ N p T s α.val β.val) : Sustains V κ N p T s γ.val δ.val :=
  fun _ m => attain_smaller ms bp le (h _ m)

def RootOptions (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p B R m d : V.obj) :=
  ∀ s, V.mem s B → ∃ q U, V.atPair R s q ∧ InternalTree.Tree V.toSets κ Φ N q U s ∧
    InternalTree.Refines V.toSets q p ∧ Norms V.toSets U q ∧ MinNorm V q U m ∧
    Sustains V κ N q U s d (V.succ d)

theorem terminal_hit {d a b e t w : Iℕ V}
    (opt : RootOptions V κ Φ N p B R m d.val) (ms : V.mem s B)
    (budget : a*t*(d+1)=d*b) (wt : w ≤ t) (l : V.obj) :
    Shares V κ Φ N p B R l m s a.val b.val e.val w.val V.empty (a*t).val := by
  obtain ⟨q,U,sq,tr,ref,norm,minN,h⟩ := opt _ ms
  rw [← next_val] at h
  have mass := sustain_smaller tr.2.1 (next_pos d) budget.le h
  apply (shares_iff (x:=0)).mpr
  refine ⟨ProductSpace.N.nonneg _,sustain_le tr.2.1 mass,.inl rfl,?_,?_⟩
  · refine .inr ⟨q,U,⟨tr,ref,norm,minN,?_⟩,mass⟩
    intro x k mx _ _
    refine ⟨s,q,U,tr.2.1,(tr.2.2 _ mx).1,sq,?_,fun _ _ => rfl⟩
    exact fun v => ⟨fun mv => ⟨mv,(tr.2.2 _ mv).1⟩,And.left⟩
  rw [zero_add,mul_comm w]
  exact (mul_le_mul_of_nonneg_left wt (ProductSpace.N.nonneg _)).trans
    (le_add_of_nonneg_right (ProductSpace.N.nonneg _))

theorem terminal_avoid (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (tr : Truncation V κ N p T f t l) (ms : V.mem s T) (nd : Node V.toSets κ N s l)
    (d : Iℕ V) (B R m : V.obj) :
    Shares V κ Φ N p B R l m s d.val (number V t*(d+1)).val V.empty
      (number V (V.app f s)).val (number V (V.app f s)*d).val V.empty := by
  obtain ⟨U,q,rs,tq,qp⟩ := slice_tree tree ms
  obtain ⟨u,tu,ev⟩ := slice_truncation rs tr
  have lt : number V (V.app f s)*d ≤ number V t*(d+1) :=
    mul_le_mul (trunc_bound tr ms) (plus_incr d ProductSpace.N.one_pos).le
      (ProductSpace.N.nonneg _) (ProductSpace.N.nonneg _)
  apply (shares_iff (y:=0) (e:=0)).mpr
  refine ⟨lt,ProductSpace.N.nonneg _,.inr ⟨q,U,⟨tq,qp,?_,?_⟩,?_⟩,.inl rfl,by rw [add_zero,add_zero]⟩
  · intro x k n g P mx cell
    have nn := (cell_data tq mx cell).2.1.1
    let a : Iℕ V := ⟨n,nn⟩
    exact ⟨n,g,P,_,(slice_cell rs mx).mp cell,plus_spec a 1,
      ProductSpace.N.sub.mp (plus_incr a ProductSpace.N.one_pos).le⟩
  · intro x k mx nx mk
    have bad := (pair_domain (node_map sc nx) (((rs.1 _).mp mx).2 _ ((node_map sc nd).2 _ mk).2)).1
    exact (lt_irrefl (number V k) (ProductSpace.N.lt.mpr (by rw [num_recover nx.1];exact bad))).elim
  apply (attain_read tq.2.1).mpr
  refine ⟨u,t,tu,?_⟩
  rw [ev _ tq.2.1]
  calc
    _ = number V t * d * number V (V.app f s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (plus_incr d ProductSpace.N.one_pos).le
        (ProductSpace.N.nonneg _)) (ProductSpace.N.nonneg _)

end
end IU11121.Spectra.FreshRows
