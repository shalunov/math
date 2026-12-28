import IU11121RowsAvoidingLimit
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

theorem finite_barrier (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (norm : Norms V.toSets T p)
    (meet : ∀ q U v, InternalTree.Condition V.toSets κ Φ N q → InternalTree.Refines V.toSets q p →
      InternalTree.Tree V.toSets κ Φ N q U v → ∃ s, V.mem s U ∧ V.mem s B)
    (ap : 0 < α) (b e : Iℕ V) :
    ∃ j, V.mem j V.omega ∧ ∀ l, V.mem l V.omega → V.sub j l →
      ∀ q, ¬AvoidingTree V κ Φ N p r B α.val b.val e.val l q := by
  have ex : ∃ j, V.mem j V.omega ∧ ∀ q, ¬AvoidingTree V κ Φ N p r B α.val b.val e.val j q := by
    by_contra! no
    obtain ⟨q,U,cq,qp,tr,dis⟩ := avoiding_limit std sc tree norm ap no
    obtain ⟨s,mu,mb⟩ := meet _ _ _ cq qp tr
    exact dis s mu mb
  obtain ⟨j,mj,no⟩ := ex
  refine ⟨j,mj,?_⟩
  rintro l _ jl q ⟨U,tr,qp,near,att,avoid⟩
  exact no q ⟨U,tr,qp,near,attain_mono att jl,fun s k ms nd mk => avoid _ _ ms nd (jl _ mk)⟩

theorem decision_barrier (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (norm : Norms V.toSets T p)
    (dense : DenseUnder V κ Φ N p D) (L m : Iℕ V) (dp : 0 < δ)
    (ap : 0 < α) (b e : Iℕ V) :
    ∃ B j, (∀ s, V.mem s B ↔ V.mem s T ∧
      DecisionRoot V κ Φ N p D δ.val (δ+1).val L.val m.val s) ∧
      V.mem j V.omega ∧ ∀ l, V.mem l V.omega → V.sub j l →
        ∀ q, ¬AvoidingTree V κ Φ N p r B α.val b.val e.val l q := by
  obtain ⟨B,rd,meet⟩ := unavoidable_roots std sc tree dense L m dp
  obtain ⟨j,mj,no⟩ := finite_barrier std sc tree norm meet ap b e
  exact ⟨B,j,rd,mj,no⟩

end
end IU11121.Spectra.FreshRows
