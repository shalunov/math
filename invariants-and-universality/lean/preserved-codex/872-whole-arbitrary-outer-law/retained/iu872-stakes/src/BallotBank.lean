import BallotTest

/-! On the bank of all words extending the fixed prefix, price failure is
exactly a positive result of the recursive strict-majority test. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o d' H : V} {f : h.BR o}

theorem exact_bank (ho : M.E o h.tape) (r : h.BR o) (i b : BN M)
    (sp : h.Spells o d' a f) (fd : M.IsFun d' a.val M.two) (k : BN M)
    (bank : ∀ p, M.E p H ↔ M.IsFun p (a ⊞ k).val M.two ∧ M.Sub d' p) :
    ∃ B, (∀ p, M.E p B ↔ M.E p H ∧ h.Approved o r.g (a ⊞ k).val p i.val b.val) ∧
      (¬ M.DPrice (M.succ M.zero) B H ↔ h.Enough ho f r a i b k) := by
  obtain ⟨G,_,eg⟩ := h.graph h.tape h.tape (fun x y => M.Flattens o x y)
    (FO.flattens .c (.prev .root) .last)
  obtain ⟨B,e⟩ := h.sep H (fun p => ∃ x y s, M.App G x y ∧ M.Sub p x ∧
      h.BCode (BR.read h o).g y (a ⊞ k).val s ∧ h.BHit r.g s i.val b.val)
    (by unfold BCode BHit Enc Sub; zf_form)
  have eb (p) : M.E p B ↔ M.E p H ∧ h.Approved o r.g (a ⊞ k).val p i.val b.val := by
    refine (e _).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨x,y,s,g,px,code,hit⟩
      obtain ⟨hx,hy,j⟩ := (eg _ _).mp g
      exact ⟨x,y,s,hx,px,hy,j,code,hit⟩
    · rintro ⟨x,y,s,hx,px,hy,j,code,hit⟩
      exact ⟨x,y,s,(eg _ _).mpr ⟨hx,hy,j⟩,px,code,hit⟩
  obtain ⟨g,lis,word⟩ := h.spell_list sp fd k bank
  refine ⟨B,eb,h.tally_exact (h.brMark ho f r a) (h.bp i (h.bp b k)) (h.brPow o k)
    lis (fun _ e' => ((eb _).mp e').1) ?_⟩
  intro j p jp
  have hp := (h.app_mem lis.1.1 jp).2
  exact (eb _).trans ((and_iff_right hp).trans
    (h.mark_iff ho r i b sp fd ((bank _).mp hp).1 (word _ _ jp)))

theorem enough_iff (ho : M.E o h.tape) (r : h.BR o) (i b : BN M)
    (sp : h.Spells o d' a f) (fd : M.IsFun d' a.val M.two) :
    h.FiniteVote o r.g a.val d' i.val b.val ↔ ∃ k, h.Enough ho f r a i b k := by
  constructor
  · rintro ⟨_,_,m,H,B,hm,nm,bank,sb,large,good⟩
    obtain ⟨k,eq⟩ := h.st_diff (a:=a) (b:=⟨m,hm⟩) nm
    have ev : m = (a ⊞ k).val := congrArg Subtype.val eq.symm
    rw [ev] at bank good
    obtain ⟨C,ec,test⟩ := h.exact_bank ho r i b sp fd k bank
    have sub : M.Sub B C := fun p e => (ec _).mpr ⟨sb p e,good p e⟩
    exact ⟨k,test.mp fun small => large (h.dprice_iff.mpr
      (h.room_join (h.room_prod (h.room_id _) (h.room_sub sub)) (h.dprice_iff.mp small)))⟩
  · rintro ⟨k,yes⟩
    obtain ⟨H,e⟩ := h.sep (h.space (a ⊞ k).val M.two) (fun p => M.Sub d' p)
      (by unfold Sub; zf_form)
    have bank (p) : M.E p H ↔ M.IsFun p (a ⊞ k).val M.two ∧ M.Sub d' p :=
      (e _).trans (and_congr h.space_iff Iff.rfl)
    obtain ⟨C,ec,test⟩ := h.exact_bank ho r i b sp fd k bank
    exact ⟨i.property,b.property,_,H,C,(a ⊞ k).property,h.st_grow a k,bank,
      fun _ e' => ((ec _).mp e').1,test.mpr yes,fun _ e' => ((ec _).mp e').2⟩

end
end IU872.ZF.Ops.Model

