import SharpActualEMSupportSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {I : V.obj → Prop} {m : Nat}

/-- The membership variable and the set itself precede the five fixed
slots b,x,y,j,A. The listed names therefore begin in slot seven. -/
private def emSupportOr : Nat → SharpBoundedFormula
  | 0 => .bot
  | m+1 => .or (.eq 0 (m+7)) (emSupportOr m)

private theorem emSupportOr_sat (s : Nat → V.obj) (m : Nat) :
    (emSupportOr m).sat V s ↔ ∃ l : Fin m, s 0 = s (l.val+7) := by
  induction m with
  | zero => exact ⟨False.elim,fun ⟨l,_⟩ => Fin.elim0 l⟩
  | succ m ih =>
    rw [emSupportOr,SharpBoundedFormula.sat_or,ih,Fin.exists_iff_castSucc]
    rfl

def sharpEMSupportSet (m : Nat) : Formula :=
  .all (sharpFIff (.mem 0 1) (emSupportOr m).compile)

/-- The finite set exists in I even when the list is empty. -/
theorem sharp_actual_em_support_set_exists (Z : SharpActualInnerZF V I)
    (z : Fin m → V.obj) (zc : ∀ l, I (z l)) :
    ∃ P, I P ∧ ∀ a, V.mem a P ↔ ∃ l, a = z l := by
  induction m with
  | zero => exact ⟨_,Z.zero,fun a => ⟨fun h => (V.laws.empty_spec a h).elim,
      fun ⟨l,_⟩ => Fin.elim0 l⟩⟩
  | succ m ih =>
    obtain ⟨P,pc,read⟩ := ih (fun l => z l.castSucc) (fun l => zc l.castSucc)
    have last := zc (Fin.last m)
    refine ⟨_,Z.union _ (Z.pair _ _ pc (Z.pair _ _ last last)),fun a => ?_⟩
    rw [V.laws.union_spec,Fin.exists_iff_castSucc]
    constructor
    · rintro ⟨D,hd,ad⟩
      rcases (V.laws.pair_spec _ _ _).mp hd with rfl|rfl
      · exact .inr ((read _).mp ad)
      · exact .inl (((V.laws.pair_spec _ _ _).mp ad).elim id id)
    · rintro (e|h)
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl e)⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(read _).mpr h⟩

theorem sharp_actual_em_support_set_sat (Z : SharpActualInnerZF V I)
    {s : Nat → V.obj} (sc : ∀ n, I (s n)) (z : Fin m → V.obj)
    (slots : ∀ l, s (l.val+5) = z l) {P : V.obj} (pc : I P) :
    sharpClassSat V.mem I (push P s) (sharpEMSupportSet m) ↔
      ∀ a, V.mem a P ↔ ∃ l, a = z l := by
  have read (a : V.obj) (ac : I a) :
      sharpClassSat V.mem I (push a (push P s))
        (sharpFIff (.mem 0 1) (emSupportOr m).compile) ↔
        (V.mem a P ↔ ∃ l, a = z l) := by
    rw [sharp_class_iff,(emSupportOr m).absolute I Z.transitive _
      (sharp_inner_env_push (sharp_inner_env_push sc pc) ac),emSupportOr_sat]
    refine iff_congr Iff.rfl (exists_congr fun l => ?_)
    change (a = s (l.val+5)) ↔ _
    rw [slots]
  constructor
  · intro H a
    constructor
    · intro ap
      have ac := Z.transitive _ _ pc ap
      exact ((read _ ac).mp (H a ac)).mp ap
    · rintro ⟨l,rfl⟩
      have ac := (slots l) ▸ sc (l.val+5)
      exact ((read _ ac).mp (H _ ac)).mpr ⟨l,rfl⟩
  · exact fun H a ac => (read a ac).mpr (H a)

end IU13B2.Dyadic.InternalTree.Loom
