import IU4101ThirdPrefixReadout

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ZeroPrefix
open IU4101SuccessorPrefix IU4101ThirdPrefixNames IU4101ThirdPrefixReadout IU4101ChartLift IU4102.Native
open IU4101FirstSuccessorAlphabet Classical
noncomputable section
namespace IU4101ThirdAlphabet
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Symbol2 (z i j D e : M.obj) :=
  e = dummySymbol M ∨ (∃ x, Symbol z i D x ∧ e = markerSymbol x) ∨
    ∃ T, ActualMaskAt j D T ∧ e = actualSymbol (SelectedFirst z i D T)

def symbol2At (z i j D : M.obj) (k : N M) :=
  if k = 0 then dummySymbol M
  else if lo (pred k) = 0 then markerSymbol (symbolAt z i D (hi (pred k)))
  else actualSymbol (SelectedFirst z i D (read M (read M D j) (hi (pred k)).v))

theorem symbol2_at_code {z i j D : Γ → M.obj} (dz : V A z) (di : V A i) (dj : V A j)
    (dd : V A D) {k : Γ → N M} (dk : Num A k) :
    V A (fun t => symbol2At (z t) (i t) (j t) (D t) (k t)) := by
  unfold symbol2At dummySymbol markerSymbol actualSymbol
  let s := dk.pred.hi
  exact V.ite (dk.eq (Num.const 0)) (V.const _) <|
    V.ite (dk.pred.lo.eq (Num.const 0))
      ((V.const (1 : N M).v).ord (symbol_at_code dz di dd s))
      ((V.const (S (1 : N M)).v).ord (selected_first_code dz di dd ((dd.rd dj).rd s.v)))

theorem symbol2_enumerates (z i j D e : M.obj) :
    (∃ k : N M, e = symbol2At z i j D k) ↔ Symbol2 z i j D e := by
  constructor
  · rintro ⟨k,rfl⟩
    rcases casesN k with rfl|⟨a,rfl⟩
    · exact .inl (by simp [symbol2At])
    · by_cases flag : lo a = 0
      · exact .inr (.inl ⟨_,(exact_symbol_alphabet _ _ _ _).mp ⟨hi a,rfl⟩,
          by simp [symbol2At,sn,pred_s,flag]⟩)
      · exact .inr (.inr ⟨_,⟨hi a,rfl⟩,by simp [symbol2At,sn,pred_s,flag]⟩)
  · intro v
    rcases v with rfl|⟨x,h,rfl⟩|⟨T,⟨k,rfl⟩,rfl⟩
    · exact ⟨0,by simp [symbol2At]⟩
    · obtain ⟨k,rfl⟩ := (exact_symbol_alphabet _ _ _ _).mpr h
      exact ⟨S (cp 0 k),by simp [symbol2At,sn,pred_s,lo_cp,hi_cp]⟩
    · exact ⟨S (cp 1 k),by simp [symbol2At,sn,pred_s,lo_cp,hi_cp,nz]⟩

theorem marker2_exact {z i j D a : M.obj} :
    Symbol2 z i j D (markerSymbol a) ↔ Symbol z i D a := by
  constructor
  · rintro (eq|⟨s,h,eq⟩|⟨T,_,eq⟩)
    · exact (nz (N.ext (op_inj eq).1)).elim
    · exact (op_inj eq).2.symm ▸ h
    · exact ((ne_of_lt (show (1 : N M) < S 1 from next _)) (N.ext (op_inj eq).1)).elim
  · intro h
    exact .inr (.inl ⟨a,h,rfl⟩)

theorem actual2_exact {z i j D a : M.obj} :
    Symbol2 z i j D (actualSymbol a) ↔ ∃ T, ActualMaskAt j D T ∧ a = SelectedFirst z i D T := by
  constructor
  · rintro (eq|⟨s,_,eq⟩|⟨T,h,eq⟩)
    · exact (sn _ (N.ext (op_inj eq).1)).elim
    · exact ((ne_of_lt (show (1 : N M) < S 1 from next _)) (N.ext (op_inj eq).1).symm).elim
    · exact ⟨T,h,(op_inj eq).2⟩
  · rintro ⟨T,h,rfl⟩
    exact .inr (.inr ⟨T,h,rfl⟩)

theorem symbols2_agree (z i j D U : M.obj) :
    (∀ e, Symbol2 z i j D e ↔ Symbol2 z i j U e) ↔
      (∀ e, Symbol z i D e ↔ Symbol z i U e) ∧ SameNestedMaskFamily z i j D U := by
  have forward {D U : M.obj} (ag : ∀ e, Symbol2 z i j D e → Symbol2 z i j U e) :
      ∀ T, ActualMaskAt j D T → ∃ T', ActualMaskAt j U T' ∧ SelectedFirst z i D T = SelectedFirst z i U T' := by
    intro T ht
    exact actual2_exact.mp (ag _ (actual2_exact.mpr ⟨T,ht,rfl⟩))
  have backward {D U : M.obj} (old : ∀ e, Symbol z i D e → Symbol z i U e)
      (new : ∀ T, ActualMaskAt j D T →
        ∃ T', ActualMaskAt j U T' ∧ SelectedFirst z i D T = SelectedFirst z i U T') :
      ∀ e, Symbol2 z i j D e → Symbol2 z i j U e := by
    rintro e (rfl|⟨a,h,rfl⟩|⟨T,h,rfl⟩)
    · exact .inl rfl
    · exact marker2_exact.mpr (old a h)
    · exact actual2_exact.mpr (new T h)
  constructor
  · intro s
    exact ⟨fun e => marker2_exact.symm.trans ((s (markerSymbol e)).trans marker2_exact),
      forward (fun e => (s e).mp),forward (fun e => (s e).mpr)⟩
  · rintro ⟨s,x,y⟩ e
    exact ⟨backward (fun e => (s e).mp) x e,backward (fun e => (s e).mpr) y e⟩

def Alphabet2 (z i j D : M.obj) :=
  pick M.empty (fun A => ∀ e, M.mem e A ↔ ∃ k : N M, e = symbol2At z i j D k)

theorem alphabet2_members (z i j D e : M.obj) :
    M.mem e (Alphabet2 z i j D) ↔ Symbol2 z i j D e := by
  obtain ⟨U,u⟩ := IU823FO.replace M.omega
    (symbol2_at_code (V.const z) (V.const i) (V.const j) (V.const D) (Num.norm (V.root M)))
  have hp (e : M.obj) : M.mem e U ↔ ∃ k : N M, e = symbol2At z i j D k := by
    refine (u e).trans ⟨?_,?_⟩
    · rintro ⟨k,kw,ek⟩
      let n : N M := ⟨k,kw⟩
      exact ⟨n,(asN_v n) ▸ ek⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n.v,n.ok,by rw [asN_v]⟩
  unfold Alphabet2
  rw [pick_spec hp (fun _ h => M.ext _ _ fun e => (h e).trans (hp e).symm)]
  exact (hp e).trans (symbol2_enumerates _ _ _ _ _)

theorem same_alphabet2_same_third_prefix {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j a₃ D U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j) (s₃ : IU4102.succ j a₃)
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    IU4102.meet S a₃ D U ↔ Alphabet2 z i j D = Alphabet2 z i j U := by
  have ze := IU4103.emptyEq P.H zv M.empty_spec
  subst z
  obtain ⟨Y₀,ey⟩ := IU4101.rowSet tw.1 (.inl za)
  let hy (x : M.obj) := (ey x).trans (IU4101TargetRows.zeroRow M tw (.inl za) x)
  have k := symbol_alphabet_exact (i:=i) hy za zv dx ux
  refine (exact_third_prefix diagram scheduled tw lad ha za ia ja zv si sj s₃ dx ux).trans ?_
  have a : SameRoster M.empty D U ∧ SameMaskFamily M.empty i D U ∧ SameNestedMaskFamily M.empty i j D U ↔
      (∀ e, Symbol2 M.empty i j D e ↔ Symbol2 M.empty i j U e) := by
    exact ⟨fun ⟨a,b,c⟩ => (symbols2_agree _ _ _ _ _).mpr ⟨k.mpr ⟨a,b⟩,c⟩,
      fun h => let ⟨ab,c⟩ := (symbols2_agree _ _ _ _ _).mp h
        let ⟨a,b⟩ := k.mp ab
        ⟨a,b,c⟩⟩
  exact a.trans ⟨fun h => M.ext _ _ fun e =>
    (alphabet2_members _ _ _ _ _).trans ((h e).trans (alphabet2_members _ _ _ _ _).symm),
    fun eq e => (alphabet2_members _ _ _ _ _).symm.trans
      ((iff_of_eq (congrArg (M.mem e) eq)).trans (alphabet2_members _ _ _ _ _))⟩

end IU4101ThirdAlphabet
