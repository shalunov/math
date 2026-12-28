import IU11121RowsDenominator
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

def FamilyQuota (V : ZFCModel.{0}) (κ : Measured.Kind) (N π τ f d l b A : V.obj) :=
  ∀ v, V.mem v A → ∃ p T a u, p = V.app π v ∧ T = V.app τ v ∧ a = V.app f v ∧
    Quota V κ N p T v a d l b u

theorem dFamilyQuota (std : StandardApp V) (κ : Measured.Kind) (N π τ f d l b A : Nat) :
    V.D (fun z => FamilyQuota V κ (z N) (z π) (z τ) (z f) (z d) (z l) (z b) (z A)) := by
  unfold FamilyQuota
  repeat' first | apply dQuota std | apply D.some | apply D.both | apply D.every | apply D.imp | apply D.atom | apply lifteq | apply tIndex | apply tApp std

theorem family_read :
    FamilyQuota V κ N π τ f d l b A ↔
      ∀ v, V.mem v A → ∃ u, Quota V κ N (V.app π v) (V.app τ v) v (V.app f v) d l b u := by
  constructor
  · intro h v mv
    obtain ⟨_,_,_,u,rfl,rfl,rfl,e⟩ := h v mv
    exact ⟨u,e⟩
  intro h v mv
  obtain ⟨u,e⟩ := h v mv
  exact ⟨_,_,_,u,rfl,rfl,rfl,e⟩

theorem quota_common_base (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (br : BranchTrees V κ Φ N A π τ) (fa : FiniteSet V A)
    (num : ∀ v, V.mem v A → V.mem (V.app f v) V.omega)
    (h : ∀ v, V.mem v A → Attains V κ N (V.app π v) (V.app τ v) v (V.app f v) δ.val l) :
    ∃ b : Iℕ V, 0 < b ∧ FamilyQuota V κ N π τ f δ.val l b.val A := by
  obtain ⟨B,rd⟩ := V.cut (V.power A)
    (push N (push π (push τ (push f (push δ.val (push l (push V.omega (V.env V.empty))))))))
    (fun z => ∃ b, V.mem b (z 7) ∧ b ≠ z 8 ∧
      FamilyQuota V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) b (z 0))
    (by repeat' first | apply dFamilyQuota std | apply D.some | apply D.both | apply D.atom | apply D.neg | apply D.equal)
  have read (a) : V.mem a B ↔ V.sub a A ∧ ∃ b : Iℕ V, 0 < b ∧ FamilyQuota V κ N π τ f δ.val l b.val a := by
    rw [rd,V.laws.power_spec]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨b,mb,ne,k⟩
      exact ⟨⟨b,mb⟩,ProductSpace.N.pos.mpr ne,k⟩
    rintro ⟨b,bp,k⟩
    exact ⟨_,b.num,ProductSpace.N.pos.mp bp,k⟩
  apply ((read A).mp (finite_induction B ?_ ?_ (j:=A) ⟨fun _ m => m,fa⟩)).2
  · exact (read _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,1,ProductSpace.N.one_pos,
      fun _ m => (V.laws.empty_spec _ m).elim⟩
  intro a i fi mi _ ma
  obtain ⟨_,b,bp,qb⟩ := (read _).mp ma
  obtain ⟨u,y,x,z,tr,mx,mz,le⟩ := h i mi
  let c : Iℕ V := ⟨y,tr.2.1⟩
  have cp : 0 < c := ProductSpace.N.pos.mpr tr.2.2.1
  refine (read _).mpr ⟨fun _ m => ((V.adjoin_iff _ _ _).mp m).elim (fi.1 _) (fun e => e.symm ▸ mi),
    b*c,times_pos bp cp,family_read.mpr ?_⟩
  intro v mv
  rcases (V.adjoin_iff _ _ _).mp mv with av|rfl
  · obtain ⟨w,qw⟩ := family_read.mp qb _ av
    exact multiply_quota std sc (br _ (fi.1 _ av)) (α:=⟨_,num _ (fi.1 _ av)⟩)
      (β:=δ) (γ:=b) qw cp
  rw [mul_comm b c]
  exact multiply_quota std sc (br _ mi) (α:=⟨_,num _ mi⟩) (β:=δ) (γ:=c)
    (f:=u) ⟨tr,x,z,mx,mz,le⟩ bp

end
end IU11121.Spectra.FreshRows
