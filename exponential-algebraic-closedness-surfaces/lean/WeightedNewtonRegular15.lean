module
public import WeightedNewtonEdges15
public import WeightedWallSpan15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.Weighted15
variable {n:ℕ} {J:Type} [Fintype J]

def asWeight (u:(Fin n→ℚ)→ₗ[ℚ]ℚ) (i:Fin n):ℝ:=u (Pi.single i 1)

theorem realizesWeight (u:(Fin n→ℚ)→ₗ[ℚ]ℚ) (x:Fin n→ℚ) :
    residueLinear (asWeight u) x=(u x:ℝ) := by
  classical
  have decomp : x=∑i,x i • Pi.single i (1:ℚ) := by
    funext j;simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
  have e:=congrArg u decomp
  rw [map_sum] at e
  simp only [map_smul,smul_eq_mul] at e
  rw [residueLinear_apply,e]
  push_cast;rfl

def tropicalTie (p:J→Fin n→ℚ) (z:Fin n→ℝ):Prop :=
  ∃i j,i≠j ∧ residueLinear z (p i)=residueLinear z (p j) ∧ ∀h,residueLinear z (p h)≤residueLinear z (p i)

theorem exposed_wall_regular {p:J→Fin n→ℚ} (inj:Function.Injective p) {a b:J} (wall:NewtonWall p a b) :
    ∃w:Fin n→ℝ, tropicalTie p w ∧ ∀ᶠ z in 𝓝 w,
      tropicalTie p z ↔ residueLinear z (p b-p a)=0 := by
  classical
  obtain ⟨ne,c,ba,peak,line⟩:=wall
  let w:=asWeight c
  have eqW(j:J):residueLinear w (p j)=(c (p j):ℝ):=realizesWeight _ _
  have eqTerm (i j:J) (hi:c (p i)<c (p j)) :
      ∀ᶠ z in 𝓝 w,residueLinear z (p i)<residueLinear z (p j) := by
    have cont(j:J): Continuous (fun z:Fin n→ℝ=>residueLinear z (p j)) := by
      simp only [residueLinear_apply];fun_prop
    apply (cont i).continuousAt.eventually_lt (cont j).continuousAt
    simp only [eqW,Rat.cast_lt];exact hi
  have stay (i j:J) : ∀ᶠ z in 𝓝 w,c (p i)<c (p j) → residueLinear z (p i)<residueLinear z (p j) := by
    by_cases h:c (p i)<c (p j)
    · filter_upwards [eqTerm i j h] with z hz _;exact hz
    · exact Eventually.of_forall fun _ hi=>False.elim (h hi)
  have reg:=eventually_all.mpr (fun i=>eventually_all.mpr (stay i))
  refine ⟨w,⟨a,b,fun e=>ne (congrArg p e),(eqW a).trans ((congrArg Rat.cast ba.symm).trans (eqW b).symm),
    fun j=>by simpa only [eqW,Rat.cast_le] using peak j⟩,?_⟩
  filter_upwards [reg] with z hz
  let h:=residueLinear z
  have transfer (i:J) (hi:c (p i)=c (p a)) : ∃s:ℚ,p i-p a=s • (p b-p a) ∧
      h (p i)-h (p a)=(s:ℝ)*h (p b-p a) := by
    obtain ⟨s,eq⟩:=line i hi
    exact ⟨s,eq,by rw [←map_sub,eq,map_smul,Rat.smul_def]⟩
  constructor
  · rintro ⟨i,j,dij,eq,maxi⟩
    have pi:c (p i)=c (p a):=le_antisymm (peak i) (le_of_not_gt (fun bad=>(hz i a bad).not_ge (maxi a)))
    have pj:c (p j)=c (p a):=le_antisymm (peak j) (le_of_not_gt (fun bad=>(hz j a bad).not_ge (eq ▸ maxi a)))
    obtain ⟨s,si,hs⟩:=transfer i pi
    obtain ⟨r,sj,hr⟩:=transfer j pj
    have sr:s≠r:=fun e=>dij (inj (sub_left_inj.mp (si.trans ((e ▸ sj).symm))))
    have equal:(s:ℝ)*h (p b-p a)=(r:ℝ)*h (p b-p a):=hs.symm.trans ((congrArg (fun t:ℝ=>t-h (p a)) eq).trans hr)
    exact (mul_eq_mul_right_iff.mp equal).resolve_left (by exact_mod_cast sr)
  · intro hzero
    change h (p b-p a)=0 at hzero
    have ba':h (p b)=h (p a):=sub_eq_zero.mp ((map_sub h _ _).symm.trans hzero)
    refine ⟨a,b,fun e=>ne (congrArg p e),ba'.symm,?_⟩
    intro j
    rcases (peak j).eq_or_lt with eq|lt
    · obtain ⟨s,_,he⟩:=transfer j eq
      rw [hzero,mul_zero] at he;exact (sub_eq_zero.mp he).le
    · exact (hz j a lt).le

end EAC.ResultI.Weighted15
end
