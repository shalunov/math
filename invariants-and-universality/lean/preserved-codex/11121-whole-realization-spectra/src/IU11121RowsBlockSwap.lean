import IU11121RowsMovingLens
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

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def BlockSwap (V : ZFCModel.{0}) (n f : V.obj) :=
  V.Map f V.omega V.omega ∧ (∀ i, V.mem i V.omega → V.app f (V.app f i) = i) ∧
    ∀ i, V.mem i n → NatAdd V.toSets i n (V.app f i)

theorem block_swap (_std : StandardApp V) (a : Iℕ V) : ∃ f, BlockSwap V a.val f := by
  obtain ⟨R,rd⟩ := V.relate V.omega V.omega (V.env a.val)
    (fun z => (V.mem (z 0) (z 2) ∧ NatAdd V.toSets (z 0) (z 2) (z 1)) ∨
      (V.mem (z 1) (z 2) ∧ NatAdd V.toSets (z 1) (z 2) (z 0)) ∨
      (z 0 = z 1 ∧ ¬ V.mem (z 0) (z 2) ∧
        ¬ ∃ i, V.mem i (z 2) ∧ NatAdd V.toSets i (z 2) (z 0))) (by solveTree11121 _std)
  obtain ⟨f,mf,ev⟩ := select rd (by
    intro x mx
    let i : Iℕ V := ⟨x,mx⟩
    by_cases m : V.mem x a.val
    · exact ⟨_,(i+a).num,.inl ⟨m,add_iff.mpr rfl⟩⟩
    by_cases k : ∃ j, V.mem j a.val ∧ NatAdd V.toSets j a.val x
    · obtain ⟨j,mj,s⟩ := k
      exact ⟨j,V.omega_ord.1 _ a.num _ mj,.inr (.inl ⟨mj,s⟩)⟩
    exact ⟨x,mx,.inr (.inr ⟨rfl,m,k⟩)⟩)
  have read (i : Iℕ V) : (i < a ∧ V.app f i.val = (i+a).val) ∨
      (∃ j : Iℕ V, j < a ∧ i = j+a ∧ V.app f i.val = j.val) ∨ V.app f i.val = i.val ∧ a ≤ i ∧
        ¬ ∃ j : Iℕ V, j < a ∧ i = j+a := by
    rcases ev _ i.num with ⟨m,s⟩|⟨m,s⟩|⟨e,m,k⟩
    · exact .inl ⟨ProductSpace.N.lt.mpr m,add_iff.mp s⟩
    · let j : Iℕ V := ⟨_,(mf.2 _ i.num).1⟩
      exact .inr (.inl ⟨j,ProductSpace.N.lt.mpr m,ProductSpace.N.ext (add_iff.mp s),rfl⟩)
    refine .inr (.inr ⟨e.symm,le_of_not_gt (fun h => m (ProductSpace.N.lt.mp h)),?_⟩)
    rintro ⟨j,ja,eq⟩
    exact k ⟨_,ProductSpace.N.lt.mp ja,add_iff.mpr (congrArg Subtype.val eq)⟩
  have lo (i : Iℕ V) (lt : i < a) : V.app f i.val = (i+a).val := by
    rcases read i with ⟨_,s⟩|⟨j,_,rfl,_⟩|⟨_,le,_⟩
    · exact s
    · exact (lt.not_ge (le_add_of_nonneg_left (ProductSpace.N.nonneg _))).elim
    exact (lt.not_ge le).elim
  have hi (i : Iℕ V) (lt : i < a) : V.app f (i+a).val = i.val := by
    rcases read (i+a) with ⟨l,_⟩|⟨j,_,e,t⟩|⟨_,_,no⟩
    · exact (l.not_ge (le_add_of_nonneg_left (ProductSpace.N.nonneg _))).elim
    · exact t.trans (congrArg Subtype.val (add_right_cancel e).symm)
    exact (no ⟨i,lt,rfl⟩).elim
  refine ⟨f,mf,?_,fun i mi => (add_iff (A:=⟨i,V.omega_ord.1 _ a.num _ mi⟩) (B:=a)).mpr
    (lo ⟨i,V.omega_ord.1 _ a.num _ mi⟩ (ProductSpace.N.lt.mpr mi))⟩
  intro x mx
  let i : Iℕ V := ⟨x,mx⟩
  change V.app f (V.app f i.val) = i.val
  rcases read i with ⟨lt,e⟩|⟨j,lt,e,t⟩|⟨t,_⟩
  · rw [e,hi i lt]
  · rw [t,lo _ lt,e]
  rw [t,t]

theorem swap_list (std : StandardApp V) :
    ∃ F B, V.Map F V.omega B ∧ ∀ n, V.mem n V.omega → BlockSwap V n (V.app F n) := by
  obtain ⟨B,bm⟩ := V.map_space V.omega V.omega
  obtain ⟨R,rd⟩ := V.relate V.omega B (V.env V.omega)
    (fun z => (∀ i, V.mem i (z 2) → V.app (z 1) (V.app (z 1) i) = i) ∧
       ∀ i, V.mem i (z 0) → NatAdd V.toSets i (z 0) (V.app (z 1) i))
    (by solveTree11121 std)
  obtain ⟨F,mf,ev⟩ := select rd (by
    intro i mi
    obtain ⟨f,m,ok⟩ := block_swap std ⟨i,mi⟩
    exact ⟨f,(bm _).mpr m,ok⟩)
  exact ⟨F,B,mf,fun _ m => ⟨(bm _).mp (mf.2 _ m).1,ev _ m⟩⟩

end
end IU11121.Spectra.FreshRows
