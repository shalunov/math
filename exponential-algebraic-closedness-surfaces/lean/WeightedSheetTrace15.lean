module
public import WeightedAffineAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {e n:ℕ} {S:Set (Vec n)} {π:Vec n→Vec e} {u:Vec e}

structure FiberFrame (S:Set (Vec n)) (π:Vec n→Vec e) (u:Vec e) where
  J:Finset ℂ
  g:↥J→Vec e→Vec n
  good:∀ᶠ v in 𝓝 u,(∀i,AnalyticAt ℂ (g i) v) ∧ Function.Injective (fun i=>g i v) ∧
    S∩π ⁻¹' {v}=range (fun i=>g i v)

theorem frame_matching (F G:FiberFrame S π u):∃(b:↥F.J≃↥G.J),∀i,F.g i=ᶠ[𝓝 u]G.g (b i):=by
  have f:=F.good.self_of_nhds
  have g:=G.good.self_of_nhds
  have same {v:Vec n}:v ∈ range (fun i=>F.g i u) ↔ v∈range (fun i=>G.g i u):=by rw [←f.2.2,←g.2.2]
  choose b hb using fun i:F.J=>(same (v:=F.g i u)).mp ⟨i,rfl⟩
  have inj:Function.Injective b:=fun i j h=>f.2.1 ((hb i).symm.trans ((congrArg (fun k=>G.g k u) h).trans (hb j)))
  have sur:Function.Surjective b:=by
    intro j;obtain ⟨i,hi⟩:=(same (v:=G.g j u)).mpr ⟨j,rfl⟩
    exact ⟨i,g.2.1 ((hb i).trans hi)⟩
  refine ⟨Equiv.ofBijective b ⟨inj,sur⟩,?_⟩
  intro i
  have sep (j:G.J):∀ᶠ v in 𝓝 u,F.g i v=G.g j v → j=b i:=by
    by_cases h:j=b i
    · exact .of_forall fun _ _=>h
    have ne:F.g i u≠G.g j u:=fun eq=>h (g.2.1 (eq.symm.trans (hb i).symm))
    exact (((f.1 i).continuousAt.sub ((g.1 j).continuousAt)).eventually_ne (sub_ne_zero.mpr ne)).mono fun _ nz eq=>(nz (sub_eq_zero.mpr eq)).elim
  filter_upwards [F.good,G.good,eventually_all.mpr sep] with v hf hg dis
  have mem:F.g i v∈range (fun j=>G.g j v):=by rw [←hg.2.2,hf.2.2];exact ⟨i,rfl⟩
  obtain ⟨j,hj⟩:=mem
  change F.g i v=G.g (b i) v
  exact hj.symm.trans (congrArg (fun j=>G.g j v) (dis j hj.symm))

variable {M:Type*} [AddCommMonoid M]
def frameTrace (S:Set (Vec n)) (π:Vec n→Vec e) (L:(Vec e→Vec n)→Vec e→M) (u:Vec e):M:=
  if h:Nonempty (FiberFrame S π u) then ∑i:↥(Classical.choice h).J,L ((Classical.choice h).g i) u else 0

theorem frameTrace_eq (L:(Vec e→Vec n)→Vec e→M)
    (locality:∀(x:Vec e) (f g:Vec e→Vec n),f=ᶠ[𝓝 x]g→L f x=L g x)
    (F:FiberFrame S π u):frameTrace S π L u=∑i:F.J,L (F.g i) u:=by
  have yes:Nonempty (FiberFrame S π u):=⟨F⟩
  rw [frameTrace,dif_pos yes]
  obtain ⟨b,h⟩:=frame_matching (Classical.choice yes) F
  exact Fintype.sum_equiv b _ _ fun i=>locality _ _ _ (h i)

theorem frameTrace_local (L:(Vec e→Vec n)→Vec e→M)
    (locality:∀(x:Vec e) (f g:Vec e→Vec n),f=ᶠ[𝓝 x]g→L f x=L g x)
    (F:FiberFrame S π u):frameTrace S π L=ᶠ[𝓝 u]fun v=>∑i:F.J,L (F.g i) v:=by
  filter_upwards [eventually_eventually_nhds.mpr F.good] with v hv
  exact frameTrace_eq L locality (FiberFrame.mk F.J F.g hv)
end EAC.ResultI.Weighted15
end
