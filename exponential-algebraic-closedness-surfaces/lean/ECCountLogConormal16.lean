module
public import StrictFieldRosenlicht15
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path Count.HP.Path.Forms StrictCone
variable {K I:Type}[Field K][Algebra ℂ K][CharZero K][Fintype I]{k l:ℕ}
def torusSlope (b:I→K)(ν:I→Row k)(y:Fin k→K)(j:Fin k):K:=∑i,(ν i j:K)*(b i*toricMon (ν i) y)
def graphSlope (b:I→K)(ν:I→Row k)(y:Fin k→K)(db:I→Fin l→K)(dx:Fin k→Fin l→K)(v:Fin l):K:=
  (∑i,toricMon (ν i) y*db i v)+∑j,torusSlope b ν y j*dx j v
theorem logarithmic_conormal (b:I→K)(ν:I→Row k)(x y:Fin k→K)(z:Fin l→K)
    (yn:∀i,y i≠0)(zero:(∑i,b i*toricMon (ν i) y)=0)
    (db:I→Fin l→K)(dx:Fin k→Fin l→K)
    (bd:∀(δ:Test K) i,δ (b i)=∑h,db i h*δ (z h))
    (xd:∀(δ:Test K) j,δ (x j)=∑h,dx j h*δ (z h))
    (li:LinearIndependent K (fun j=>omega (x j) (y j)))
    (non:∃j,torusSlope b ν y j≠0):
    ∃h,graphSlope b ν y db dx h≠0:=by
  classical
  by_contra! no
  have rel:∑j,torusSlope b ν y j • omega (x j) (y j)=0:=by
    funext δ
    have dr:=congrArg δ zero
    simp only [map_sum,map_zero,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib] at dr
    have dd(i):δ (toricMon (ν i) y)=(toricMon (ν i) y)*(∑j,(ν i j:K)*(δ (y j)/y j)):=by
      have e:=field_dlog_mon δ y yn (ν i)
      simp only [zsmul_eq_mul] at e
      simpa only [mul_comm] using (div_eq_iff (toricMon_nz _ yn)).mp e
    let T(j):=torusSlope b ν y j
    have a1:(∑i,b i*δ (toricMon (ν i) y))=∑j,T j*(δ (y j)/y j):=by
      simp_rw [dd,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _;dsimp [T,torusSlope];rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
    have a2:(∑i,toricMon (ν i) y*δ (b i))=∑h,(∑i,toricMon (ν i) y*db i h)*δ (z h):=by
      simp_rw [bd δ,Finset.mul_sum];rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
    have a3:(∑j,T j*δ (x j))=∑h,(∑j,T j*dx j h)*δ (z h):=by
      simp_rw [xd δ,Finset.mul_sum];rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
    have zz:(∑h,(∑i,toricMon (ν i) y*db i h)*δ (z h))+(∑j,T j*δ (x j))=0:=by
      rw [a3,←Finset.sum_add_distrib]
      apply Finset.sum_eq_zero;intro h _;rw [←add_mul]
      change graphSlope b ν y db dx h*δ (z h)=0;rw [no,zero_mul]
    change (∑j,torusSlope b ν y j • omega (x j) (y j)) δ=0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,omega,mul_sub,Finset.sum_sub_distrib]
    rw [a1,a2] at dr
    change (∑j,T j*(δ (y j)/y j))-(∑j,T j*δ (x j))=0
    linear_combination dr-zz
  obtain ⟨j,nd⟩:=non
  exact nd ((Fintype.linearIndependent_iff.mp li) _ rel j)
end EAC.ResultI.Weighted15.Block16
end
