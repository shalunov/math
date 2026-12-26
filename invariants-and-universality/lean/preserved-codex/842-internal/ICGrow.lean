import ICSchedule
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
def incFormula (z w Y q F g i p : V) :=
  ∃ m n M B, op m n p ∧ G g i M ∧
    (∀ r, e r B ↔ e r F ∧
      ∃ a A, sub a Y ∧ inverseImage q a A ∧ sliced z w m M A r) ∧
    ∀ a r, G n a r → supValues B a r
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem namedFits (C q κ : V) : named (fits z w C q κ) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,pB⟩ := h.namedLaws C
  obtain ⟨F,pF⟩ := h.sep B (fun L =>
    ∀ a A r s, inverseImage q a A → G κ a r → G L A s → sub s r) (by fm)
  exact ⟨F,fun m => (pF m).trans (and_congr_left' (pB m))⟩

theorem buildIncreases (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (fg : fn g (N w) (law z w (allY C))) :
    ∃ f, fn f (N w) (fits z w C q κ) ∧
      ∀ i j m n M, succ i j → G f i m → G f j n → G g i M → increase z w C Y q κ m M n := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F,pF⟩ := h.namedFits C q κ
  obtain ⟨a,oa⟩ := h.fitsZero fq pk
  have eq {i m M n : V} (im : G g i M) : (e n F ∧
      ∃ p, op m n p ∧ incFormula z w Y q F g i p) ↔
      fits z w C q κ n ∧ increase z w C Y q κ m M n := by
    constructor
    · rintro ⟨nf,p,o,m',n',M',B,o',im',ps,sv⟩
      obtain ⟨rfl,rfl⟩ := opUnique o' o
      rw [fg.unique im' im (fg.typed im).1] at ps
      have on' := (pF _).mp nf
      exact ⟨on',B,fun r => (ps _).trans (and_congr_left' (pF r)),on'.1,sv⟩
    · rintro ⟨on',B,ps,ln,sv⟩
      obtain ⟨p,o⟩ := h.opExists m n
      exact ⟨(pF _).mpr on',p,o,m,n,M,B,o,im,
        fun r => (ps _).trans (and_congr_left' (pF r).symm),sv⟩
  obtain ⟨f,ff,_,pf⟩ := h.runSteps ((pF _).mpr oa) (incFormula z w Y q F g) (by fm) (by
    intro i m ni mf
    obtain ⟨M,im⟩ := fg.val ni
    obtain ⟨n,pn,u⟩ := h.increaseExists fq pk ((pF _).mp mf) (fg.typed im).2
    exact ⟨n,(eq im).mpr pn,fun r v => u _ ((eq im).mp v)⟩)
  exact ⟨f,ff.toRange (fun _ u => (pF _).mp u),fun i j m n M ij im jn iM =>
    ((eq iM).mp ⟨(ff.typed jn).2,pf i j m n ij im jn⟩).2⟩
end ZF
end
end IU842
