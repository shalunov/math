module
public import WeightedWallBanks15
@[expose] public section
noncomputable section
open Set Finset
namespace EAC.ResultI.Weighted15
variable {J:Type} [Fintype J]
/-- An actual upper-envelope breakpoint, not an arbitrary equality
between two supports: choose the last intercept at the minimum slope,
then the first time a larger-slope line reaches it. -/
theorem exposed_breakpoint (d c:J→ℚ) (move:∃i j,d i≠d j) :
    ∃ (a b:J) (t:ℚ), d a<d b ∧ c a+t*d a=c b+t*d b ∧ ∀j,c j+t*d j≤c a+t*d a := by
  classical
  obtain ⟨u,v,diff⟩:=move
  letI : Nonempty J:=⟨u⟩
  obtain ⟨a₀,_,mn⟩:=Finset.exists_min_image (Finset.univ:Finset J) d Finset.univ_nonempty
  let bot:=Finset.univ.filter (fun j=>d j=d a₀)
  have nb:bot.Nonempty:=⟨a₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  obtain ⟨a,ha,mx⟩:=Finset.exists_max_image bot c nb
  have da:d a=d a₀:=(Finset.mem_filter.mp ha).2
  let upp:=Finset.univ.filter (fun j=>d a<d j)
  have nu:upp.Nonempty := by
    by_contra! h
    have eqAll (j:J): d j=d a := by
      apply le_antisymm _ (da ▸ mn j (Finset.mem_univ _))
      apply le_of_not_gt;intro gt
      have : j∈upp:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩
      rw [h] at this;simpa using this
    exact diff ((eqAll u).trans (eqAll v).symm)
  let cut(j:J):=(c a-c j)/(d j-d a)
  obtain ⟨b,hb,first⟩:=Finset.exists_min_image upp cut nu
  have gap:d a<d b:=(Finset.mem_filter.mp hb).2
  have ee:cut b*(d b-d a)=c a-c b := div_mul_cancel₀ _ (sub_ne_zero.mpr gap.ne')
  refine ⟨a,b,cut b,gap,by linarith,?_⟩
  intro j
  by_cases hi:d a<d j
  · have cb:=first j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have hs:cut b*(d j-d a)≤c a-c j:=(le_div_iff₀ (sub_pos.mpr hi)).mp cb
    linarith
  · have eq:d j=d a:=le_antisymm (le_of_not_gt hi) (da ▸ mn j (Finset.mem_univ _))
    have cm:=mx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.trans da⟩)
    rw [eq];linarith
end EAC.ResultI.Weighted15
end
