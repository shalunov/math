import IU851Fraction
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem decode_value {x : M.obj} (g : IU845.Good (basis M) x) : UnitValue M (swap M x) := by
  by_cases o : x = full M
  · rw [o,←swap_one M,involution]
    exact .inr (.inl rfl)
  have tag : x ≠ M.one := fun e => tag_not_frac M
    (g.1 _ (e.symm ▸ (show M.mem M.empty M.one from IU823FO.next (0 : N M))))
  rw [show swap M x = x by simp [swap,o,tag]]
  have iff' (i j : N M) : Below M x i j ↔ M.mem (M.ordered i.v j.v) x := by
    simp [Below,tag,Sets.atPair]
  refine .inr (.inr ⟨fun _ h => frac_parts (g.1 _ h),?_,?_,?_⟩)
  · intro n d k e hd he lt h
    exact (iff' _ _).mpr (g.mem (rat_code n d hd)
      ⟨_,(iff' _ _).mp h,rat_code k e he⟩ ((rat_lt _ _ _ _ _ _).mpr lt))
  · intro n d h
    have a := (iff' _ _).mp h
    have hd := nz ((frac_lt _ _).mp (g.1 _ a))
    obtain ⟨y,b,l⟩ := g.round (x:=rat n d hd) ⟨_,a,rat_code _ _ _⟩
    obtain ⟨k,e,he,rfl⟩ := as_ratio y
    exact ⟨_,_,(iff' _ _).mpr ((g.iff (rat_code k e he)).mpr b),(rat_lt _ _ _ _ _ _).mp l⟩
  by_contra! all
  apply o
  apply M.ext
  intro p
  refine ⟨fun u => (one845 M _).mpr (g.1 _ u),fun u => ?_⟩
  obtain ⟨i,j,rfl,l⟩ := frac_parts ((one845 M _).mp u)
  exact (iff' i j).mp (all i j l)

theorem has_rat {x : M.obj} (u : UnitValue M x) (n d : N M) (h : d ≠ 0) :
    IU845.Has (swap M x) (rat n d h) ↔ Below M x n d :=
  ((encode_value u).iff (rat_code n d h)).symm.trans (below_swap u n d)

theorem adds_iff {x y z : M.obj} (u : UnitValue M x) (v : UnitValue M y) (w : UnitValue M z) :
    Adds M x y z ↔ IU845.CutSum M.omega (swap M x) (swap M y) (swap M z) := by
  have a := encode_value u
  have b := encode_value v
  have c := encode_value w
  constructor
  · rintro (⟨e,rfl⟩|⟨e,rfl⟩|⟨nx,ny,t⟩)
    · exact .inl ⟨(swap_empty _).mpr e,rfl⟩
    · exact .inr (.inl ⟨(swap_empty _).mpr e,rfl⟩)
    refine IU845.SumAt.cut (b:=basis M) ?_ a b c
      (fun h => nx ((swap_empty _).mp h)) (fun h => ny ((swap_empty _).mp h))
    intro r
    obtain ⟨n,d,h,rfl⟩ := as_ratio r
    rw [has_rat w,t n d h]
    constructor
    · rintro ⟨i,j,k,e,hj,he,l,m,p⟩
      exact ⟨rat i j hj,rat k e he,(has_rat u _ _ _).mpr l,(has_rat v _ _ _).mpr m,
        (rat_lt_add _ _ _ _ _ _ _ _ _).mpr p⟩
    rintro ⟨s,t',l,m,p⟩
    obtain ⟨i,j,hj,rfl⟩ := as_ratio s
    obtain ⟨k,e,he,rfl⟩ := as_ratio t'
    exact ⟨i,j,k,e,hj,he,(has_rat u _ _ _).mp l,(has_rat v _ _ _).mp m,
      (rat_lt_add _ _ _ _ _ _ _ _ _).mp p⟩
  intro s
  by_cases nx : x = M.empty
  · refine .inl ⟨nx,swap_inj.mp ?_⟩
    rcases s with ⟨_,e⟩|⟨h,e⟩|⟨h,_⟩
    · exact e.symm
    · rw [←e,nx,(swap_empty _).mp h]
    · exact (h ((swap_empty _).mpr nx)).elim
  by_cases ny : y = M.empty
  · refine .inr (.inl ⟨ny,swap_inj.mp ?_⟩)
    rcases s with ⟨h,_⟩|⟨_,e⟩|⟨_,h,_⟩
    · exact (nx ((swap_empty _).mp h)).elim
    · exact e.symm
    · exact (h ((swap_empty _).mpr ny)).elim
  have sum := IU845.CutSum.sumAt (b:=basis M) s a b
    (fun h => nx ((swap_empty _).mp h)) (fun h => ny ((swap_empty _).mp h))
  refine .inr (.inr ⟨nx,ny,?_⟩)
  intro n d h
  rw [←has_rat w n d h,sum]
  constructor
  · rintro ⟨r,t,l,m,p⟩
    obtain ⟨i,j,hj,rfl⟩ := as_ratio r
    obtain ⟨k,e,he,rfl⟩ := as_ratio t
    exact ⟨i,j,k,e,hj,he,(has_rat u _ _ _).mp l,(has_rat v _ _ _).mp m,
      (rat_lt_add _ _ _ _ _ _ _ _ _).mp p⟩
  rintro ⟨i,j,k,e,hj,he,l,m,p⟩
  exact ⟨rat i j hj,rat k e he,(has_rat u _ _ _).mpr l,(has_rat v _ _ _).mpr m,
    (rat_lt_add _ _ _ _ _ _ _ _ _).mpr p⟩

end IU851.Join
