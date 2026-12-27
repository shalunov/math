import IU4101ThirdPrefixRange

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101SuccessorPrefix IU4101ThirdPrefixNames
open IU4102.Native Classical
noncomputable section
namespace IU4101FirstAddressRanks
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 17000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem zero_not_scheduled {w a z : M.obj}
    (H : IU4102.ZF M.obj) (hw : IU4102.omega w) (zv : IU4102.void z) : ¬ TripleRank w a z z := by
  rintro ⟨t,b,f,n,_,_,_,nw,nz,run,fz⟩
  rcases IU4103.natCases H hw n nw with nv|⟨k,kw,kn⟩
  · exact nz (IU4103.emptyEq H nv zv)
  · obtain ⟨x,kx⟩ := IU4103.total run.1 kw
    obtain ⟨p,q,xp,pq,qz⟩ := run.2.2 k n x z kn kx fz
    exact zv q ((qz q).mpr (.inr rfl))

/-- Unwinds the actual physical triple-run by one step. The preceding
    triple rank is itself scheduled-eligible unless it is a genuine zero
    or limit root; no case split on ambient finite naturals is used. -/
theorem previous_triple_shape {w a z u v p q : M.obj}
    (H : IU4102.ZF M.obj) (hw : IU4102.omega w) (zv : IU4102.void z)
    (a₁ : IU4102.succ u p) (a₂ : IU4102.succ p q) (a₃ : IU4102.succ q v)
    (hv : TripleRank w a z v) : (IU4102.void u ∨ IU4102.lim u) ∨ TripleRank w a z u := by
  obtain ⟨t,b,f,n,ta,lt,shape,nw,nz,run,fv⟩ := hv
  rcases IU4103.natCases H hw n nw with nv|⟨k,kw,kn⟩
  · exact (nz (IU4103.emptyEq H nv zv)).elim
  · obtain ⟨x,kx⟩ := IU4103.total run.1 kw
    obtain ⟨p',q',sp,sq,sv⟩ := run.2.2 k n x v kn kx fv
    have eq := IU4101.succUniq H sv a₃
    subst q'
    have eq := IU4101.succUniq H sq a₂
    subst p'
    have eq := IU4101.succUniq H sp a₁
    subst x
    by_cases k0 : k = z
    · subst k
      exact .inl ((IU4103.unique run.1 run.2.1 kx) ▸ shape)
    · exact .inr ⟨t,b,f,k,ta,lt,shape,kw,k0,run,kx⟩

theorem no_parent_zero_through_third (P : RawPlan M)
    {L C E Q W T A G K J B F' S Y p z i j r Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K J P.X B F' S Y p P.O)
    (lad : IU4102.ladder M.omega P.a L)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) (sr : IU4102.succ j r)
    (rz : IU4102.val T r Z) : ∀ k parent n, ¬ ParentCoord Z k parent n := by
  intro k parent n h
  obtain ⟨s,t,u,v,a,b,⟨l,_,_,_,st,ls,lt⟩,_,_,_,_,_⟩ :=
    (diagram.toFixedBank.toFixedHardware.parents r Z k parent n rz).mp h
  have par : M.mem parent r := ladderStrict lad ls lt ((st t).mpr (.inr rfl))
  have tr := scheduled l t parent lt
  rcases (sr parent).mp par with pa|rfl
  · rcases (sj parent).mp pa with pa|rfl
    · rcases (si parent).mp pa with pa|rfl
      · exact zv parent pa
      · exact zero_not_scheduled P.H P.hw zv tr
    · exact first_successor_not_scheduled P.H P.hw zv si tr
  · exact second_successor_not_scheduled P.H P.hw zv si sj tr

theorem fourth_rank_not_scheduled {w a z i j r s : M.obj}
    (H : IU4102.ZF M.obj) (hw : IU4102.omega w) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j) (sr : IU4102.succ j r) (ss : IU4102.succ r s) :
    ¬ TripleRank w a z s := by
  intro h
  rcases previous_triple_shape H hw zv sj sr ss h with (iv|il)|it
  · exact iv z ((si z).mpr (.inr rfl))
  · exact il.2 ⟨z,si⟩
  · exact first_successor_not_scheduled H hw zv si it

theorem fifth_rank_not_scheduled {w a z i j r s t : M.obj}
    (H : IU4102.ZF M.obj) (hw : IU4102.omega w) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j) (sr : IU4102.succ j r) (ss : IU4102.succ r s)
    (st : IU4102.succ s t) : ¬ TripleRank w a z t := by
  intro h
  rcases previous_triple_shape H hw zv sr ss st h with (jv|jl)|jt
  · exact jv i ((sj i).mpr (.inr rfl))
  · exact jl.2 ⟨i,sj⟩
  · exact second_successor_not_scheduled H hw zv si sj jt

/-- If the sixth positive rank has a non-root physical parent, it is
    necessarily at the third positive rank. The fixed slot index and
    parent value still have to be read via the actual parent bank. -/
theorem sixth_parent_rank (P : RawPlan M)
    {L C E Q W T A G K J B F' S Y p z i j r s t u Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K J P.X B F' S Y p P.O)
    (lad : IU4102.ladder M.omega P.a L)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) (sr : IU4102.succ j r)
    (ss : IU4102.succ r s) (st : IU4102.succ s t) (su : IU4102.succ t u)
    (uz : IU4102.val T u Z) {k parent n : M.obj} (h : ParentCoord Z k parent n) : parent = r := by
  obtain ⟨s₀,t₀,u₀,v₀,a,b,⟨l,_,_,_,st₀,ls,lt⟩,_,_,_,_,_⟩ :=
    (diagram.toFixedBank.toFixedHardware.parents u Z k parent n uz).mp h
  have par : M.mem parent u := ladderStrict lad ls lt ((st₀ t₀).mpr (.inr rfl))
  have tr := scheduled l t₀ parent lt
  rcases (su parent).mp par with pa|rfl
  · rcases (st parent).mp pa with pa|rfl
    · rcases (ss parent).mp pa with pa|rfl
      · rcases (sr parent).mp pa with pa|rfl
        · rcases (sj parent).mp pa with pa|rfl
          · rcases (si parent).mp pa with pa|rfl
            · exact (zv parent pa).elim
            · exact (zero_not_scheduled P.H P.hw zv tr).elim
          · exact (first_successor_not_scheduled P.H P.hw zv si tr).elim
        · exact (second_successor_not_scheduled P.H P.hw zv si sj tr).elim
      · rfl
    · exact (fourth_rank_not_scheduled P.H P.hw zv si sj sr ss tr).elim
  · exact (fifth_rank_not_scheduled P.H P.hw zv si sj sr ss st tr).elim

end IU4101FirstAddressRanks
