import IU4101InternalVaryingPathBanks
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def AddressWordLast (e f n k U : V) : Prop :=
  ∃ word digit : V, val e word k ∧ val word n digit ∧ val f digit U

def addressWordLastF (e f n k U : Nat) : IU4102.F :=
  ex (ex (both (valF (e+2) 1 (k+2)) (both (valF 1 (n+2) 0)
    (valF (f+2) 0 (U+2)))))

theorem addressWordLastS (env : Nat → V) (e f n k U : Nat) :
    sat (addressWordLastF e f n k U) env ↔
      AddressWordLast (env e) (env f) (env n) (env k) (env U) := by
  simp only [addressWordLastF,AddressWordLast,exS,andS,valS,push]

theorem address_word_last_bank (H : ZF V) {w ell K e f n : V}
    (en : succ n ell)
    (eg : graph e (fun word => maps word ell w) (el w))
    (eo : ∀ k : V, k ∈ w → ∃ word : V, val e word k)
    (ei : ∀ word word' k : V, val e word k → val e word' k → word = word')
    (fm : maps f w K) :
    ∃ R : V, maps R w K ∧ ∀ k U : V, val R k U ↔ k ∈ w ∧
      AddressWordLast e f n k U := by
  apply makeGraph (A := el w) (B := el K) H ⟨w,fun _ => Iff.rfl⟩ (AddressWordLast e f n)
    (ex (both (pairF 1 2 0) (addressWordLastF 3 4 5 2 0)))
    (push e (push f fun _ => n))
    (by intros; simp only [exS,andS,pairS,addressWordLastS,push])
    (by rintro _ _ _ ⟨_,_,_,_,h⟩; exact (typed fm h).2)
  intro k kw
  obtain ⟨word,eW⟩ := eo k kw
  have wordM := (typed eg eW).1
  obtain ⟨digit,dW⟩ := total wordM (succMem en)
  obtain ⟨U,fu⟩ := total fm (typed wordM dW).2
  refine ⟨U,fun t => ⟨?_,fun e => ⟨word,digit,eW,dW,e.symm ▸ fu⟩⟩⟩
  rintro ⟨word',digit',ew',dw',ft⟩
  have eq := ei _ _ _ ew' eW
  subst word'
  have eq := unique wordM dw' dW
  subst digit'
  exact unique fm ft fu

theorem addressed_mask_bank (H : ZF V) {w ell K e f n g : V}
    (en : succ n ell)
    (eg : graph e (fun word => maps word ell w) (el w))
    (eo : ∀ k : V, k ∈ w → ∃ word : V, val e word k)
    (ei : ∀ word word' k : V, val e word k → val e word' k → word = word')
    (fm : maps f w K) :
    ∃ R : V, graph R (el w) (fun U => sub U w) ∧
      ∀ k m : V, val R k m ↔ k ∈ w ∧
        ∃ S : V, AddressWordLast e f n k S ∧ MaskFor w g S m := by
  obtain ⟨B,Bg,Bv⟩ := address_word_last_bank H en eg eo ei fm
  obtain ⟨R,Rg,rv⟩ := mask_roster (g := g) H Bg
  refine ⟨R,Rg,fun k m => (rv k m).trans (and_congr_right fun kw =>
    exists_congr fun S => and_congr_left fun _ => ?_)⟩
  exact (Bv k S).trans ⟨And.right,fun al => ⟨kw,al⟩⟩

theorem addressed_mask_actual_prefix {w A e f n g R p word k digit S m : V}
    (read : ∀ k' m' : V, val R k' m' ↔ k' ∈ w ∧
      ∃ U : V, AddressWordLast e f n k' U ∧ MaskFor w g U m')
    (eg : graph e (fun w' => ∃ ell : V, succ n ell ∧ maps w' ell w) (el w))
    (ei : ∀ word word' k : V, val e word k → val e word' k → word = word')
    (fm : maps f w A)
    (pref : PhysicalPrefix w p n word)
    (wk : val e word k) (pd : val p n digit) (fs : val f digit S) (rm : val R k m) :
    MaskFor w g S m := by
  obtain ⟨ell,_,en,wp⟩ := pref
  obtain ⟨_,U,⟨word',digit',wk',wd',fu⟩,mask⟩ := (read k m).mp rm
  have ee := ei _ _ _ wk' wk
  subst word'
  obtain ⟨_,_,tg⟩ := (typed eg wk).1
  have h : val word n digit := (valPast wp).mpr ⟨succMem en,pd⟩
  have ed := unique tg wd' h
  subst digit'
  exact unique fm fu fs ▸ mask

end IU4101InternalCollapse
