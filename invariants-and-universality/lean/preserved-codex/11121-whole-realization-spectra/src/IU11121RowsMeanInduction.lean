import IU11121RowsMeanStep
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

def MeanSystem (V : ZFCModel.{0}) (κ : Measured.Kind) (N T B J : V.obj) (h d : Iℕ V) :=
  FiniteSet V J ∧ TerminalRows V κ N T (V.app B h.val) J h.val d ∧
    ∀ k : Iℕ V, k < h → ∀ s, V.mem s T → Node V.toSets κ N s k.val →
      StepLinks V κ N k.val T s (V.app B k.val) (V.app B (k+1).val) J

theorem backward_mean (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {d k t h l : Iℕ V} (norm : MinNorm V p T (1:Iℕ V).val)
    (sys : MeanSystem V κ N T B J h d)
    (tr : Truncation V κ N p T f t.val l.val) (hl : h ≤ l) (below : k ≤ h) :
    MeanBound V κ Φ N p T B l.val J (number V J).val d.val t.val f k.val := by
  have ind := V.induct
    (push Φ (push N (push p (push T (push B (push l.val (push J (push (number V J).val
      (push d.val (push t.val (push f (push h.val (V.env V.omega)))))))))))))
    (fun z => ∀ j, V.mem j (z 13) → NatAdd V.toSets j (z 0) (z 12) →
      MeanBound V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) j)
    (by repeat' first | apply dMeanBound std | apply codeNatAdd | apply D.every | apply D.imp | apply D.atom)
  obtain ⟨w,eq⟩ := internal_gap below
  refine ind ?_ ?_ _ w.num k.val k.num ((add_iff (A:=k) (B:=w)).mpr (congrArg Subtype.val eq))
  · intro j mj sum
    let a : Iℕ V := ⟨j,mj⟩
    have le := (add_iff (A:=a) (B:=0)).mp sum
    rw [add_zero] at le
    have sj : j = h.val := le.symm
    subst j
    exact mean_terminal tree tr sys.1 sys.2.1
  intro i mi ih j mj sum
  let a : Iℕ V := ⟨j,mj⟩
  let b : Iℕ V := ⟨i,mi⟩
  change NatAdd V.toSets a.val (V.succ b.val) h.val at sum
  rw [← next_val,add_iff] at sum
  have eq' : h = a+1+b := by
    rw [show h = a+(b+1) from ProductSpace.N.ext sum]
    ring
  have le : a+1 ≤ h := by rw [eq'];exact le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  exact mean_prev std sc tree norm tr (ProductSpace.N.lt.mp (step_le.mp (le.trans hl)))
    sys.1 (sys.2.2 _ (step_le.mp le))
    (ih _ (a+1).num ((add_iff (A:=a+1) (B:=b)).mpr (congrArg Subtype.val eq')))

theorem root_mean (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {d k t h l : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (norm : MinNorm V p T (1:Iℕ V).val) (sys : MeanSystem V κ N T B J h d)
    (tr : Truncation V κ N p T f t.val l.val) (hl : h ≤ l) (below : k ≤ h) :
    ∃ (a b e : Iℕ V) (u : V.obj), 0 < b ∧ a*t*(d+1) = d*b ∧ internalExp 2 k*e ≤ b ∧
      ScoreRow V κ Φ N p (V.app B k.val) l.val r J b.val u ∧
      number V J * (amountAt V f r*a) ≤ unitTotal V J u + number V J * e := by
  obtain ⟨a,b,e,nums,lvl⟩ := backward_mean std sc tree norm sys tr hl below
  let A : Iℕ V := ⟨a,nums.1⟩
  let B' : Iℕ V := ⟨b,nums.2.1⟩
  let E : Iℕ V := ⟨e,nums.2.2.1⟩
  obtain ⟨bp,eq,small⟩ := (numbers_iff (a:=A) (b:=B') (e:=E) (k:=k) (t:=t) (d:=d)).mp nums
  obtain ⟨u,w,_,pw,rfl,h⟩ := lvl _ tree.2.1 nd
  rw [← map_at tr.1 pw,← num_recover (tr.1.2 _ tree.2.1).1] at h
  exact ⟨A,B',E,u,bp,eq,small,(row_estimate sys.1 (a:=A) (b:=B') (e:=E)
    (w:=amountAt V f r)).mp h⟩

end
end IU11121.Spectra.FreshRows
