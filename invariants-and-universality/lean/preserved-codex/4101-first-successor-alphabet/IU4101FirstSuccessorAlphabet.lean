import IU4101FirstSuccessorObservation

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology
open IU4101ZeroPrefix IU4101SuccessorPrefix IU4101FirstSuccessorObservation
open IU4101ChartLift IU4101BottomRecords IU4101BottomWords IU4102.Native Classical
noncomputable section
namespace IU4101FirstSuccessorAlphabet
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def selectedLetterSet (z D mask : M.obj) :=
  IU311Internal.cut M (IU311Internal.Cantor M) (Holds z D mask)

theorem selected_letter_set_code {z D mask : Γ → M.obj}
    (dz : V A z) (dd : V A D) (dm : V A mask) :
    V A (fun t => selectedLetterSet (z t) (D t) (mask t)) :=
  IU311Internal.vCut (V.const _) (holds_code dz.up dd.up dm.up (V.last A))

theorem holds_actual_letter (z D mask e : M.obj) :
    Holds z D mask e ↔
      ∃ x, SelectedRange z D mask x ∧ e = (letter (IU4101ProductRows.zeroEncode x)).v := by
  constructor
  · rintro ⟨k,km,e⟩
    rw [name_read_vertex] at e
    exact ⟨_,⟨k,km,rfl⟩,e⟩
  · rintro ⟨x,⟨k,km,rfl⟩,e⟩
    exact ⟨k,km,(name_read_vertex z D k).symm ▸ e⟩

theorem selected_letter_mem (z D mask e : M.obj) :
    M.mem e (selectedLetterSet z D mask) ↔ Holds z D mask e := by
  unfold selectedLetterSet
  rw [IU311Internal.mem_cut _ (holds_code (V.const z) (V.const D) (V.const mask) (V.root M))]
  constructor
  · exact And.right
  · intro h
    obtain ⟨r,_,rfl⟩ := (holds_actual_letter z D mask e).mp h
    exact ⟨(IU311Internal.real_iff _ _).mpr ⟨_,rfl⟩,h⟩

theorem selected_letter_set_exact {P : RawPlan M} {Y z D U S T : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (ux : M.mem U P.X) :
    selectedLetterSet z D S = selectedLetterSet z U T ↔
      ∀ x, SelectedRange z D S x ↔ SelectedRange z U T x := by
  constructor
  · intro global
    have transport {a b l r : M.obj}
        (ax : M.mem a P.X) (bx : M.mem b P.X)
        (eq : selectedLetterSet z a l = selectedLetterSet z b r) :
        ∀ x, SelectedRange z a l x → SelectedRange z b r x := by
      intro x sel
      let e := (letter (IU4101ProductRows.zeroEncode x)).v
      have h := (holds_actual_letter z a l e).mpr ⟨x,sel,rfl⟩
      obtain ⟨y,sy,ee⟩ := (holds_actual_letter z b r e).mp
        ((selected_letter_mem z b r e).mp (eq ▸ (selected_letter_mem z a l e).mpr h))
      obtain ⟨i,_,rfl⟩ := sel
      obtain ⟨j,jm,rfl⟩ := sy
      let ra := physical_zero_roster za zv ax
      let rb := physical_zero_roster za zv bx
      exact ⟨j,jm,zero_encode_inj P.H hy (IU4103.typed ra (legal_read_old ra i.ok)).2
        (IU4103.typed rb (legal_read_old rb j.ok)).2 (letter_readback (Real.ext ee))⟩
    exact fun x => ⟨transport dx ux global x,transport ux dx global.symm x⟩
  · intro agree
    apply M.ext
    intro e
    refine (selected_letter_mem _ _ _ _).trans
      ((holds_actual_letter _ _ _ _).trans (Iff.trans ?_
        ((holds_actual_letter _ _ _ _).symm.trans (selected_letter_mem _ _ _ _).symm)))
    exact exists_congr fun x => and_congr_left' (agree x)

def dummySymbol (M : Model.{u}) := M.ordered (0 : N M).v M.empty
def markerSymbol (e : M.obj) := M.ordered (1 : N M).v e
def actualSymbol (S₀ : M.obj) := M.ordered (S (1 : N M)).v S₀

def symbolAt (z i D : M.obj) (k : N M) :=
  if k = 0 then dummySymbol M
  else if lo (pred k) = 0 then markerSymbol (nameAt z D (hi (pred k))).v
  else actualSymbol (selectedLetterSet z D (read M (read M D i) (hi (pred k)).v))

theorem symbol_at_code {z i D : Γ → M.obj} {k : Γ → N M}
    (dz : V A z) (di : V A i) (dd : V A D) (dk : Num A k) :
    V A (fun t => symbolAt (z t) (i t) (D t) (k t)) := by
  unfold symbolAt dummySymbol markerSymbol actualSymbol
  let s := dk.pred.hi
  exact V.ite (dk.eq (Num.const 0)) (V.const _) <|
    V.ite (dk.pred.lo.eq (Num.const 0))
      ((V.const (1 : N M).v).ord (name_at_code dz dd s).v)
      ((V.const (S (1 : N M)).v).ord (selected_letter_set_code dz dd ((dd.rd di).rd s.v)))

def Symbol (z i D e : M.obj) :=
  e = dummySymbol M ∨ (∃ x, letters z D x ∧ e = markerSymbol x) ∨
    ∃ S₀, ActualMaskAt i D S₀ ∧ e = actualSymbol (selectedLetterSet z D S₀)

theorem exact_symbol_alphabet (z i D e : M.obj) :
    (∃ k : N M, e = symbolAt z i D k) ↔ Symbol z i D e := by
  constructor
  · rintro ⟨k,rfl⟩
    rcases casesN k with rfl|⟨j,rfl⟩
    · exact .inl (by simp [symbolAt])
    · by_cases flag : lo j = 0
      · exact .inr (.inl ⟨_,⟨hi j,rfl⟩,by simp [symbolAt,sn,pred_s,flag]⟩)
      · exact .inr (.inr ⟨_,⟨hi j,rfl⟩,by simp [symbolAt,sn,pred_s,flag]⟩)
  · rintro (rfl|⟨x,⟨k,rfl⟩,rfl⟩|⟨S,⟨k,rfl⟩,rfl⟩)
    · exact ⟨0,by simp [symbolAt]⟩
    · exact ⟨S (cp 0 k),by simp [symbolAt,sn,pred_s,lo_cp,hi_cp]⟩
    · exact ⟨IU823FO.S (cp 1 k),by simp [symbolAt,sn,pred_s,lo_cp,hi_cp,nz]⟩


theorem marker_exact {z i D e : M.obj} :
    Symbol z i D (markerSymbol e) ↔ letters z D e := by
  constructor
  · rintro (eq|⟨s,h,eq⟩|⟨S₀,_,eq⟩)
    · exact (nz (N.ext (op_inj eq).1)).elim
    · exact (op_inj eq).2.symm ▸ h
    · exact ((ne_of_lt (show (1 : N M) < S 1 from next _)) (N.ext (op_inj eq).1)).elim
  · intro h; exact .inr (.inl ⟨e,h,rfl⟩)

theorem actual_exact {z i D e : M.obj} :
    Symbol z i D (actualSymbol e) ↔ ∃ s, ActualMaskAt i D s ∧ e = selectedLetterSet z D s := by
  constructor
  · rintro (eq|⟨s,_,eq⟩|⟨S₀,h,eq⟩)
    · exact (sn _ (N.ext (op_inj eq).1)).elim
    · exact ((ne_of_lt (show (1 : N M) < S 1 from next _)) (N.ext (op_inj eq).1).symm).elim
    · exact ⟨S₀,h,(op_inj eq).2⟩
  · rintro ⟨S₀,h,rfl⟩; exact .inr (.inr ⟨S₀,h,rfl⟩)

theorem symbol_alphabet_exact {P : RawPlan M} {Y z i D U : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (za : M.mem z P.a) (zv : IU4102.void z) (dx : M.mem D P.X) (ux : M.mem U P.X) :
    (∀ e, Symbol z i D e ↔ Symbol z i U e) ↔
      SameRoster z D U ∧ SameMaskFamily z i D U := by
  constructor
  · intro same
    have eq : ∀ e, letters z D e ↔ letters z U e :=
      fun e => marker_exact.symm.trans ((same (markerSymbol e)).trans marker_exact)
    refine ⟨(letters_iff_same_roster P hy za zv dx ux).mp eq,?_⟩
    constructor
    · intro S₀ h
      have v : Symbol z i D (actualSymbol (selectedLetterSet z D S₀)) :=
        actual_exact.mpr ⟨S₀,h,rfl⟩
      obtain ⟨T,th,te⟩ := actual_exact.mp ((same _).mp v)
      exact ⟨T,th,(selected_letter_set_exact hy za zv dx ux).mp te⟩
    · intro T h
      have v : Symbol z i U (actualSymbol (selectedLetterSet z U T)) :=
        actual_exact.mpr ⟨T,h,rfl⟩
      obtain ⟨S₀,sh,se⟩ := actual_exact.mp ((same _).mpr v)
      exact ⟨S₀,sh,(selected_letter_set_exact hy za zv ux dx).mp se⟩
  · rintro ⟨same,ff,rev⟩
    have eq := (letters_iff_same_roster P hy za zv dx ux).mpr same
    have transport {a b : M.obj}
        (ax : M.mem a P.X) (bx : M.mem b P.X)
        (transfer : ∀ e, letters z a e → letters z b e)
        (move : ∀ S₀, ActualMaskAt i a S₀ → ∃ T, ActualMaskAt i b T ∧
          ∀ e, SelectedRange z a S₀ e ↔ SelectedRange z b T e) :
        ∀ e, Symbol z i a e → Symbol z i b e := by
      rintro e (rfl|⟨x,l,rfl⟩|⟨S₀,ms,rfl⟩)
      · exact .inl rfl
      · exact .inr (.inl ⟨x,transfer x l,rfl⟩)
      · obtain ⟨T,t,te⟩ := move S₀ ms
        exact actual_exact.mpr ⟨T,t,(selected_letter_set_exact hy za zv ax bx).mpr te⟩
    exact fun e => ⟨transport dx ux (fun e => (eq e).mp) ff e,
      transport ux dx (fun e => (eq e).mpr) rev e⟩

def Alphabet (z i D : M.obj) :=
  pick M.empty (fun A => ∀ e, M.mem e A ↔
    ∃ k : N M, e = symbolAt z i D k)

theorem alphabet_members (z i D e : M.obj) :
    M.mem e (Alphabet z i D) ↔ Symbol z i D e := by
  obtain ⟨U,u⟩ := IU823FO.replace M.omega
    (symbol_at_code (V.const z) (V.const i) (V.const D) (Num.norm (V.root M)))
  have hp (e : M.obj) : M.mem e U ↔ ∃ k : N M, e = symbolAt z i D k := by
    refine (u e).trans ⟨?_,?_⟩
    · rintro ⟨k,kw,ek⟩
      let n : N M := ⟨k,kw⟩
      exact ⟨n,(asN_v n) ▸ ek⟩
    · rintro ⟨n,rfl⟩; exact ⟨n.v,n.ok,by rw [asN_v]⟩
  unfold Alphabet
  have v := pick_spec (b:=M.empty) (p:=fun Z => ∀ e, M.mem e Z ↔ ∃ k : N M, e = symbolAt z i D k)
    hp (fun _ h => M.ext _ _ fun e => (h e).trans (hp e).symm)
  rw [v,hp]
  exact exact_symbol_alphabet _ _ _ _

theorem same_alphabet_same_actual_second_prefix {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j D U : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (zv : IU4102.void z)
    (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (dx : M.mem D P.X) (ux : M.mem U P.X) :
    IU4102.meet S j D U ↔ Alphabet z i D = Alphabet z i U := by
  have ze := IU4103.emptyEq P.H zv M.empty_spec
  subst z
  obtain ⟨R,er⟩ := IU4101.rowSet tw.1 (.inl za)
  let ry (x : M.obj) := (er x).trans (IU4101TargetRows.zeroRow M tw (.inl za) x)
  refine (exact_second_prefix diagram scheduled tw lad ha za ia zv si sj dx ux).trans
    ((symbol_alphabet_exact ry za zv dx ux).symm.trans ⟨?_,?_⟩)
  · intro same
    exact M.ext _ _ (fun e => (alphabet_members _ _ _ _).trans ((same e).trans (alphabet_members _ _ _ _).symm))
  · intro eq e
    exact (alphabet_members _ _ _ _).symm.trans
      ((iff_of_eq (congrArg (M.mem e) eq)).trans (alphabet_members _ _ _ _))

end IU4101FirstSuccessorAlphabet
