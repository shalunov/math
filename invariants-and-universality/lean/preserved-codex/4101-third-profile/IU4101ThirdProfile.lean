import IU4101ThirdAlphabet
import IU4101DualSuccessorPlacement

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRestriction IU4101ThirdAlphabet IU4101ThirdPrefixNames
open IU4101DualSuccessorPlacement IU4101DenseMixed Classical
noncomputable section
namespace IU4101ThirdProfile
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- At the second successor there is no address parent. An actual
    rank-two letter therefore reads twice the membership of an *actual*
    preceding value; markers compare the full tagged preceding letter. -/
def rank2Digit (p e : M.obj) :=
  if tag p = S (1 : N M) then
    if tag e = S (1 : N M) then digit p (value e) else 0
  else digit p e

def rank2Profile (p e : M.obj) := cp (tag p) (rank2Digit p e)

theorem rank2_digit_code {p e : Γ → M.obj} (dp : V A p) (de : V A e) :
    Num A (fun t => rank2Digit (p t) (e t)) :=
  Num.cond ((Num.norm (IU311Internal.vFirstCodeAll dp)).eq (Num.const (S 1)))
    (Num.cond ((Num.norm (IU311Internal.vFirstCodeAll de)).eq (Num.const (S 1)))
      (digit_code dp (IU311Internal.vSecondCodeAll de)) (Num.const 0)) (digit_code dp de)

theorem rank2_profile_code {p e : Γ → M.obj} (dp : V A p) (de : V A e) :
    Num A (fun t => rank2Profile (p t) (e t)) :=
  (Num.norm (IU311Internal.vFirstCodeAll dp)).cp (rank2_digit_code dp de)

theorem rank2_marker (d e : M.obj) :
    rank2Digit (markerSymbol d) e = (if d = e then (1 : N M) else 0) := by
  unfold rank2Digit
  rw [tag_marker,ite_eq_right (ne_of_lt (next (1 : N M))),digit_marker]

theorem actual_rank2_digit (s a : M.obj) :
    rank2Digit (actualSymbol s) (actualSymbol a) =
      (if M.mem a s then S (1 : N M) else 0) := by
  unfold rank2Digit
  rw [tag_actual,ite_eq_left rfl,tag_actual,ite_eq_left rfl,digit_actual,value,actualSymbol,
    IU311Internal.secondCode_exact]

theorem second_has_actual_lower (z i D T a : M.obj)
    (h : M.mem a (SelectedFirst z i D T)) : Symbol z i D (actualSymbol a) := by
  obtain ⟨k,_,eq⟩ := (selected_first_read _ _ _ _ _).mp h
  apply actual_exact.mpr
  exact ⟨_,⟨k,rfl⟩,eq⟩

theorem profile2_exact (z i j D : M.obj) {p q : M.obj}
    (hp : Symbol2 z i j D p) (hq : Symbol2 z i j D q) :
    (∀ e, Symbol z i D e → rank2Profile p e = rank2Profile q e) ↔ p = q := by
  constructor
  · intro eq
    have tagEq := (cp_inj (eq (dummySymbol M) (.inl rfl))).1
    have h12 : (1 : N M) ≠ S (1 : N M) := ne_of_lt (next (1 : N M))
    rcases hp with rfl|⟨v,hv,rfl⟩|⟨R,_,rfl⟩ <;>
      rcases hq with rfl|⟨w,hw,rfl⟩|⟨T,_,rfl⟩
    · rfl
    · rw [tag_dummy,tag_marker] at tagEq
      exact (nz tagEq.symm).elim
    · rw [tag_dummy,tag_actual] at tagEq
      exact (sn _ tagEq.symm).elim
    · rw [tag_marker,tag_dummy] at tagEq
      exact (nz tagEq).elim
    · have ep := (cp_inj (eq v hv)).2
      rw [rank2_marker,rank2_marker,ite_eq_left rfl] at ep
      by_cases e : w = v
      · rw [e]
      · rw [ite_eq_right e] at ep
        exact (nz ep).elim
    · rw [tag_marker,tag_actual] at tagEq
      exact (h12 tagEq).elim
    · rw [tag_actual,tag_dummy] at tagEq
      exact (sn _ tagEq).elim
    · rw [tag_actual,tag_marker] at tagEq
      exact (h12 tagEq.symm).elim
    · apply congrArg actualSymbol
      apply M.ext
      intro a
      constructor
      · intro yes
        have k := (cp_inj (eq _ (second_has_actual_lower _ _ _ _ _ yes))).2
        rw [actual_rank2_digit,actual_rank2_digit,ite_eq_left yes] at k
        exact Classical.byContradiction (fun no => (sn _) (k.trans (ite_eq_right no)))
      · intro yes
        have k := (cp_inj (eq _ (second_has_actual_lower _ _ _ _ _ yes))).2
        rw [actual_rank2_digit,actual_rank2_digit,ite_eq_left yes] at k
        exact Classical.byContradiction (fun no => (sn _) (k.symm.trans (ite_eq_right no)))
  · rintro rfl
    exact fun _ _ => rfl

def profiles2 (z i j D : M.obj) (p : N M) :=
  rank2Profile (symbol2At z i j D (lo p)) (symbolAt z i D (hi p))

theorem profiles2_inside (z i j D : M.obj) : Inside (profiles2 z i j D) := by
  let p := Num.norm (V.root M)
  exact graph_exists (rank2_profile_code
    (symbol2_at_code (V.const z) (V.const i) (V.const j) (V.const D) p.lo)
    (symbol_at_code (V.const z) (V.const i) (V.const D) p.hi))

def Distinguishes (z i j D : M.obj) (B n : N M) :=
  ∀ a b : N M, a ≤ B → b ≤ B →
    (∀ k : N M, k < n → rank2Profile (symbol2At z i j D a) (symbolAt z i D k) =
      rank2Profile (symbol2At z i j D b) (symbolAt z i D k)) →
    symbol2At z i j D a = symbol2At z i j D b

theorem sufficient_prefix2 (z i j D : M.obj) (B : N M) :
    ∃ n : N M, B < n ∧ Distinguishes z i j D B n := by
  obtain ⟨m,h⟩ := IU4101LookupSeparation.finite_visible_restriction
    (profiles2_inside z i j D) (S B)
  refine ⟨plus (S B) m,tll (next B) (leP (S B) m),?_⟩
  intro a b ha hb eq
  have h' := (h a b (ltS.mpr ha) (ltS.mpr hb)).mp
    (fun k km => by simp only [profiles2,lo_cp,hi_cp]; exact eq k (tll km (leQ _ _)))
  apply (profile2_exact z i j D ((symbol2_enumerates _ _ _ _ _).mp ⟨a,rfl⟩)
    ((symbol2_enumerates _ _ _ _ _).mp ⟨b,rfl⟩)).mp
  intro e em
  obtain ⟨k,rfl⟩ := (exact_symbol_alphabet _ _ _ _).mpr em
  simpa only [profiles2,lo_cp,hi_cp] using h' k

end IU4101ThirdProfile
