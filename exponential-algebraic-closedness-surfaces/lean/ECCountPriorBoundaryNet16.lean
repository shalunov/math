module
public import NativeChartInput14
public import AllChartInput14
public import PolynomialCover
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
open Count Count.HP Count.HP.Geo Count.HP.Uniform.Product14
variable {n:ℕ}
theorem chart_net {X:Set (Space n)} {K B:ℕ}(h:StrongCover 1 1 K B X)(N:ℕ)(np:0<N):
    ∃c:Fin K→Fin N→Space n,∀x∈X,∃i j,∀v,|x v-c i j v|≤(N:ℝ)⁻¹ * B:=by
  obtain ⟨g,jet,covers⟩:=h
  refine ⟨fun i j=>g i (center (fun _:Fin 1=>j)),?_⟩
  intro x hx
  obtain ⟨i,t,mem,rfl⟩:=covers x hx
  obtain ⟨a,an⟩:=center_cover np mem
  have ea:(fun _:Fin 1=>a 0)=a:=funext fun j=>congrArg a (Subsingleton.elim (0:Fin 1) j)
  refine ⟨i,a 0,?_⟩
  intro v
  change |g i t v-g i (center (fun _:Fin 1=>a 0)) v|≤_
  rw [ea]
  obtain ⟨_,D,hd,eq,hb⟩:=jet i v
  have bound:=one_step hd.weak (0:Index 1) (by intro j;show 0<1;decide) (center_mem np a) mem an (by positivity)
    (fun j z hz _=>hb (bump 0 j) (fun l=>by simp [bump];split <;> decide) z hz)
  rw [eq] at bound;simpa using bound
theorem bounded_family_net (A:Set (Set (Space n)))(hA:Family true A)
    (dim:∀X∈A,DimLE 1 X)(bd:∀X∈A,∀x∈X,inBox x):
    ∃K B:ℕ,∀X∈A,∀N:ℕ,0<N→∃c:Fin K→Fin N→Space n,∀x∈X,∃i j,∀v,|x v-c i j v|≤(N:ℝ)⁻¹ * B:=by
  obtain ⟨K,B,cover⟩:=Count.HP.Uniform.Minor14.all_tame_charts Count.HP.Path.native_unary (p:=1) (by decide) 1 A hA dim bd
  exact ⟨K,B,fun X hx N np=>chart_net (cover X hx) N np⟩
end EAC.ResultI.Weighted15.BoundaryNet
end
