import IU4101FirstSuccessorObservation
import IU4101FirstSuccessorAlphabet

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ZeroPrefix
open IU4101SuccessorPrefix IU4101FirstSuccessorObservation IU4101BottomRecords
open IU4101FirstSuccessorAlphabet IU4101ChartLift IU4102.Native Classical
noncomputable section
namespace IU4101ThirdPrefixNames
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 24000000
set_option maxRecDepth 9600
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem second_successor_not_scheduled {w a z i j : M.obj}
    (H : IU4102.ZF M.obj) (hw : IU4102.omega w) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    ¬ TripleRank w a z j := by
  rintro ⟨t,b,f,n,_,_,_,nw,nz,run,fj⟩
  rcases IU4103.natCases H hw n nw with nv|⟨k,kw,kn⟩
  · exact nz (IU4103.emptyEq H nv zv)
  · obtain ⟨x,kx⟩ := IU4103.total run.1 kw
    obtain ⟨p,q,xp,pq,qj⟩ := run.2.2 k n x j kn kx fj
    have e := IU4101.succUniq H qj sj
    subst q
    have e' := IU4101.succUniq H pq si
    subst p
    exact zv x ((xp x).mpr (.inr rfl))

theorem second_successor_has_no_parent (P : RawPlan M)
    {L C E Q W T A G K M' B F' S Y p z i j Z : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) (iz : IU4102.val T j Z) :
    ∀ k r m, ¬ ParentCoord Z k r m := by
  intro k r m v
  obtain ⟨n,s,t,u,e,g,⟨l,_,_,_,_,ni,_⟩,_,_,_,_,_⟩ :=
    (diagram.toFixedBank.toFixedHardware.parents j Z k r m iz).mp v
  exact second_successor_not_scheduled P.H P.hw zv si sj (scheduled l n j ni)

private theorem selected_names_sub (z D U : M.obj) :
    M.sub (selectedLetterSet z D U) (IU311Internal.Cantor M) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := (selected_letter_mem _ _ _ _).mp ha
  exact (M.power_spec _ _).mpr (nameAt z D (S i)).sub

def FirstValue (z i D : M.obj) (k : N M) := selectedLetterSet z D (read M (read M D i) k.v)

theorem first_value_code {z i D : Γ → M.obj} (dz : V A z) (di : V A i) (dd : V A D)
    {k : Γ → N M} (dk : Num A k) :
    V A (fun x => FirstValue (z x) (i x) (D x) (k x)) :=
  selected_letter_set_code dz dd ((dd.rd di).rd dk.v)

def PicksFirst (z i D T x : M.obj) :=
  ∃ k : N M, M.mem k.v T ∧ x = FirstValue z i D k

theorem picks_first_code {z i D T x : Γ → M.obj} (dz : V A z) (di : V A i) (dd : V A D)
    (dt : V A T) (dx : V A x) : IU823FO.D A (fun t => PicksFirst (z t) (i t) (D t) (T t) (x t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.v.mem dt.up).and (dx.up.eq (first_value_code dz.up di.up dd.up k))

def SelectedFirst (z i D T : M.obj) :=
  IU311Internal.cut M (M.power (IU311Internal.Cantor M)) (PicksFirst z i D T)

theorem selected_first_code {z i D T : Γ → M.obj} (dz : V A z) (di : V A i) (dd : V A D)
    (dt : V A T) : V A (fun x => SelectedFirst (z x) (i x) (D x) (T x)) :=
  IU311Internal.vCut (V.const _) (picks_first_code dz.up di.up dd.up dt.up (V.last A))

theorem selected_first_read (z i D T x : M.obj) :
    M.mem x (SelectedFirst z i D T) ↔ PicksFirst z i D T x := by
  unfold SelectedFirst
  rw [IU311Internal.mem_cut _ (picks_first_code (V.const z) (V.const i) (V.const D) (V.const T) (V.root M))]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨k,_,eq⟩ := h
  rw [eq]
  exact (M.power_spec _ _).mpr (selected_names_sub _ _ _)

end IU4101ThirdPrefixNames
