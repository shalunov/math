import IU11121RowsMeanMark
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

def CutPass (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p r B a b e j : V.obj) :=
  ∃ q, AvoidingTree V κ Φ N p r B a b e j q

theorem dCutPass (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p r B a b e j : Nat) :
    V.D (fun z => CutPass V κ (z Φ) (z N) (z p) (z r) (z B) (z a) (z b) (z e) (z j)) := by
  unfold CutPass
  apply D.some
  apply dAvoidingTree std

theorem cut_pass_mono (h : CutPass V κ Φ N p r B a b e j) (sub : V.sub l j) :
    CutPass V κ Φ N p r B a b e l := by
  obtain ⟨q,U,tr,ref,near,att,avoid⟩ := h
  exact ⟨q,U,tr,ref,near,attain_mono att sub,fun x k m n mk => avoid x k m n (sub _ mk)⟩

theorem common_survival_cut (std : StandardApp V) (κ : Measured.Kind)
    (Φ N p r B a b e : V.obj) (fj : FiniteSet V J) :
    ∃ h : Iℕ V, ∀ i, V.mem i J → CutPass V κ Φ N p r (V.app B i) a b e h.val →
      ∀ j, V.mem j V.omega → CutPass V κ Φ N p r (V.app B i) a b e j := by
  obtain ⟨R,rr⟩ := V.relate J V.omega (push Φ (push N (push p (push r (push B
    (push a (push b (push e (V.env V.omega)))))))))
    (fun z => ∃ C, C = V.app (z 6) (z 0) ∧
      (CutPass V κ (z 2) (z 3) (z 4) (z 5) C (z 7) (z 8) (z 9) (z 1) →
        ∀ j, V.mem j (z 10) → CutPass V κ (z 2) (z 3) (z 4) (z 5) C (z 7) (z 8) (z 9) j))
    (by repeat' first | apply dCutPass std | apply D.some | apply D.both | apply D.every | apply D.imp | apply D.atom | apply lifteq | apply tApp std | apply tIndex)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro i _
    by_cases all : ∀ j, V.mem j V.omega → CutPass V κ Φ N p r (V.app B i) a b e j
    · exact ⟨_,V.laws.infinity.1.1,_,rfl,fun _ => all⟩
    push Not at all
    obtain ⟨j,m,no⟩ := all
    exact ⟨j,m,_,rfl,fun pass => (no pass).elim⟩)
  obtain ⟨h,bound⟩ := numeric_image_bound fj mf
  refine ⟨h,?_⟩
  intro i mi pass
  obtain ⟨_,rfl,all⟩ := ev _ mi
  exact all (cut_pass_mono pass ((ord_mem V.omega_ord h.num).1 _ (bound _ mi)))

theorem high_score_pass (bp : 0 < β)
    (score : Survives V κ Φ N p B l r α.val β.val) (ge : β ≤ α*δ) :
    CutPass V κ Φ N p r B (1:Iℕ V).val δ.val V.one l := by
  rcases score with empty|⟨q,U,⟨tr,ref,ok⟩,att⟩
  · have az : α = 0 := ProductSpace.N.ext empty
    rw [az,zero_mul] at ge
    exact (bp.not_ge ge).elim
  simp only [Bool.false_eq_true,ite_false] at ok
  exact ⟨q,U,tr,ref,ok.1,attain_smaller tr.2.1 bp (by rw [one_mul];exact ge) att,ok.2⟩

end
end IU11121.Spectra.FreshRows
