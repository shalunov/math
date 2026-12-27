import MatchSupport

/-! Work entirely on the binary tape carrier. A prefix budget can be
weakened or restricted to any smaller open set. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

def CapOpen (O : V) := M.Sub O h.tape ∧
  ∀ t, M.E t O → ∃ n c, M.E n M.N ∧ M.IsFun c n M.two ∧ M.Sub c t ∧
    ∀ u, M.E u h.tape → M.Sub c u → M.E u O

def TapeLarge (A : V) := ∃ k, M.E k M.N ∧ ∀ O, h.PrefixCap k h.tape O →
  ∃ t, M.E t h.tape ∧ M.E t A ∧ ¬ M.E t O

theorem cap_open (cap : h.PrefixCap k h.tape O) : h.CapOpen O := ⟨cap.1,cap.2.1⟩

theorem cap_nothing (k : V) : h.PrefixCap k h.tape M.zero := by
  refine ⟨fun _ e => (h.empty e).elim,fun _ e => (h.empty e).elim,?_⟩
  intro n hn B eb
  apply h.dprice_empty
  intro c hc
  obtain ⟨fc,hit⟩ := (eb _).mp hc
  obtain ⟨t,ht,ct⟩ := h.ballot_extend (a:=⟨n,hn⟩) fc
  exact h.empty (hit _ ht ct)

theorem cap_words (le : M.Sub k l) : Room M (h.space k M.two) (h.space l M.two) := by
  obtain ⟨H,diff⟩ := h.sep l (fun i => ¬ M.E i k) (by zf_form)
  obtain ⟨z',fz,_⟩ := h.const_fun H h.zero_bit
  apply h.room_rel (fun x y => M.IsFun y l M.two ∧ M.Sub x y ∧ M.Sub z' y) (by unfold Sub IsFun; zf_form)
  · intro x hx
    obtain ⟨y,fy,xy,zy⟩ := h.dyadic_patch le diff (h.space_iff.mp hx) fz
    exact ⟨y,h.space_iff.mpr fy,⟨fy,xy,zy⟩,fun _ ht e =>
      h.split_eq diff (h.space_iff.mp hx) fz (h.space_iff.mp ht) fy e.2.1 e.2.2 xy zy⟩
  · intro x u y hx hu xy uy
    apply h.fun_ext (h.space_iff.mp hx) (h.space_iff.mp hu)
    intro i hi b ib
    obtain ⟨v,_,iv,_⟩ := (h.space_iff.mp hu).2 _ hi
    exact h.app_unique xy.1 (uy.2.1 _ iv) (xy.2.1 _ ib) ▸ iv

theorem cap_smaller (cap : h.PrefixCap l h.tape O) (le : M.Sub k l)
    (opn : h.CapOpen P) (sub : M.Sub P O) : h.PrefixCap k h.tape P := by
  refine ⟨opn.1,opn.2,?_⟩
  intro n hn B eb
  obtain ⟨C,ec⟩ := h.sep (h.space n M.two)
    (fun c => ∀ t, M.E t h.tape → M.Sub c t → M.E t O) (by unfold Sub; zf_form)
  have co := cap.2.2 n hn C (fun _ => (ec _).trans (and_congr h.space_iff Iff.rfl))
  have bc : M.Sub B C := by
    intro c hc
    obtain ⟨fc,hit⟩ := (eb c).mp hc
    exact (ec c).mpr ⟨h.space_iff.mpr fc,fun t ht ct => sub _ (hit t ht ct)⟩
  exact h.dprice_iff.mpr
    (h.room_join (h.room_prod (h.cap_words le) (h.room_sub bc)) (h.dprice_iff.mp co))

theorem cap_table : ∃ T, ∀ k O, M.App T k O ↔ M.E k M.N ∧ h.PrefixCap k h.tape O := by
  let R := fun k O => h.CapOpen O ∧ ∀ n, M.E n M.N → ∀ B H, M.Bits n H →
    (∀ c, M.E c B ↔ M.IsFun c n M.two ∧ ∀ t, M.E t h.tape → M.Sub c t → M.E t O) →
      M.DPrice k B H
  obtain ⟨T,_,e⟩ := h.graph M.N (M.pow h.tape) R
    (by unfold R CapOpen DPrice Bits Cross Injects IsFun Sub; zf_form)
  refine ⟨T,?_⟩
  intro k O
  rw [e]
  constructor
  · rintro ⟨hk,_,⟨sub,opn⟩,ok⟩
    exact ⟨hk,sub,opn,fun n hn B => ok n hn B _ (fun _ => h.space_iff)⟩
  · rintro ⟨hk,cap⟩
    refine ⟨hk,h.pow.mpr cap.1,h.cap_open cap,?_⟩
    intro n hn B H bits bank
    have eq : H = h.space n M.two := h.ext fun c => (bits c).trans h.space_iff.symm
    exact eq.symm ▸ cap.2.2 n hn B bank

include h in
theorem cap_min (p : V → Prop) (fo : M.FO p) (ex : ∃ i, M.E i M.N ∧ p i) :
    ∃ i, M.E i M.N ∧ p i ∧ ∀ j, M.E j i → ¬ p j := by
  obtain ⟨T,et⟩ := h.sep M.N p fo
  obtain ⟨i,hi,pi⟩ := ex
  let R := fun n => (∃ j, M.E j n ∧ M.E j T) →
    ∃ l, M.E l T ∧ ∀ j, M.E j l → ¬ M.E j T
  have go : R (M.succ i) := by
    refine h.nat_ind R (by unfold R; zf_form) (fun ⟨_,e,_⟩ => (h.empty e).elim) ?_
      (h.ind.2 _ hi)
    intro n _ ih w
    by_cases l : ∃ j, M.E j n ∧ M.E j T
    · exact ih l
    obtain ⟨j,hj,jt⟩ := w
    obtain rfl := (h.succ.mp hj).resolve_left fun e => l ⟨_,e,jt⟩
    exact ⟨j,jt,fun a e v => l ⟨a,e,v⟩⟩
  obtain ⟨l,e,small⟩ := go ⟨i,h.ord_next,(et i).mpr ⟨hi,pi⟩⟩
  obtain ⟨hl,pl⟩ := (et l).mp e
  exact ⟨l,hl,pl,fun j hj v => small j hj ((et j).mpr ⟨(h.nat_props hl).1 _ hj,v⟩)⟩

end
end IU872.ZF.Ops.Model

