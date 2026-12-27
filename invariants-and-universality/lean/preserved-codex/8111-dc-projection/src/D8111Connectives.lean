import D8111Absoluteness

/-! Synchronized codes for Boolean operations in two membership
structures. Both evaluations use the very same labels. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}


def pairList (a b : Real M) (i : N M) := if i = 0 then a else b
theorem pairList_in (a b : Real M) : ListIn (pairList a b) := by
  intro Γ A i d
  unfold RV pairList
  simp only [apply_ite Real.v]
  exact V.ite (d.eq (Num.const 0)) (V.const _) (V.const _)

def Reads (r : Real M) (P : Plays M → Prop) :=
  Well r ∧ ∀ p, P p ↔ eval (playBasis M) r (addr p)
variable {r a₀ b₀ : Real M} {P Q : Plays M → Prop}
theorem read_neg (a : Reads a₀ P) (d : Graft r (compTag M) (fun _ => a₀)) :
    Reads r (fun p => ¬P p) := by
  have h := d.well (fun _ => a.1)
  refine ⟨h,fun p => ?_⟩
  rw [eval,recurse _ _ _ h,d.1 _ len_nil,gate_comp]
  exact not_congr ((a.2 p).trans
    (d.branch (playBasis M) (fun _ => RV.const a₀) (fun _ => a.1) _ 0).symm)

theorem read_or (a : Reads a₀ P) (b : Reads b₀ Q) (d : Graft r (unionTag M) (pairList a₀ b₀)) :
    Reads r (fun p => P p ∨ Q p) := by
  have w (i) : Well (pairList a₀ b₀ i) := by unfold pairList; split; exact a.1; exact b.1
  have h := d.well w
  refine ⟨h,fun p => ?_⟩
  rw [eval,recurse _ _ _ h,d.1 _ len_nil,gate_union]
  refine Iff.trans ?_ (exists_congr (d.branch (playBasis M) (pairList_in a₀ b₀) w _)).symm
  constructor
  · rintro (v|v)
    · exact ⟨0,by simpa only [pairList,ite_true] using (a.2 p).mp v⟩
    exact ⟨S 0,by simpa only [pairList,ite_eq_right (sn _)] using (b.2 p).mp v⟩
  rintro ⟨i,v⟩
  unfold pairList at v
  split at v
  · exact .inl ((a.2 _).mpr v)
  exact .inr ((b.2 _).mpr v)

variable {I : Model.{u}}
namespace Inclusion
variable (E : Inclusion I M)
theorem drop_eq (w : N I) : E.num (dropW w) = dropW (E.num w) := by
  rw [dropW,dropW,← E.lo_eq,← E.pred_eq]
  apply E.tab_eq (shifted w)
  intro i; rw [E.look_eq,E.succ]
theorem graft_map {q : Real I} {l : N I} {F : N I → Real I} {G : N M → Real M}
    (d : Graft q l F) (e : ∀ i, E.real (F i) = G (E.num i)) :
    Graft (E.real q) (E.num l) G := by
  constructor
  · intro w h
    obtain ⟨i,rfl⟩ := E.onto w
    rw [← E.lo_eq,← E.zero,E.eqN] at h
    rw [← E.tag_eq,d.1 i h]
  intro w h
  obtain ⟨i,rfl⟩ := E.onto w
  rw [← E.lo_eq,← E.zero,ne_eq,E.eqN] at h
  rw [← E.tag_eq,d.2 i h,E.tag_eq,e,E.drop_eq,first,first,E.look_eq,E.zero]

def Aligned (L : Plays I → Prop) (P : Plays M → Prop) :=
  ∃ q, IU8111DC.Reads q L ∧ IU8111DC.Reads (E.real q) P
variable {E} {L T : Plays I → Prop}
theorem Aligned.neg (a : E.Aligned L P) : E.Aligned (fun p => ¬L p) (fun p => ¬P p) := by
  obtain ⟨q,d,e⟩ := a
  obtain ⟨y,h⟩ := graft_exists (F:=fun _ => q) (compTag I) (fun _ => RV.const q)
  refine ⟨y,read_neg d h,read_neg e ?_⟩
  have g := E.graft_map (G:=fun _ => E.real q) h (fun _ => rfl)
  rwa [compTag,E.cp_eq,E.one,E.zero] at g
theorem Aligned.or (a : E.Aligned L P) (b : E.Aligned T Q) :
    E.Aligned (fun x => L x ∨ T x) (fun x => P x ∨ Q x) := by
  obtain ⟨q,d,e⟩ := a
  obtain ⟨v,f,g⟩ := b
  obtain ⟨y,h⟩ := graft_exists (F:=pairList q v) (unionTag I) (pairList_in q v)
  refine ⟨y,read_or d f h,read_or e g ?_⟩
  have z (i) : E.real (pairList q v i) = pairList (E.real q) (E.real v) (E.num i) := by
    simp only [pairList,← E.zero,E.eqN,apply_ite E.real]
  have k := E.graft_map h z
  rwa [unionTag,E.cp_eq,E.zero] at k
theorem Aligned.and (a : E.Aligned L P) (b : E.Aligned T Q) :
    E.Aligned (fun x => L x ∧ T x) (fun x => P x ∧ Q x) := by
  have e {p q : Prop} : (¬(¬p ∨ ¬q)) ↔ p ∧ q :=
    ⟨fun m => ⟨not_not.mp fun c => m (.inl c),not_not.mp fun c => m (.inr c)⟩,
     fun m z => z.elim (fun c => c m.1) (fun c => c m.2)⟩
  simpa only [e] using (a.neg.or b.neg).neg
theorem Aligned.empty_iff (a : E.Aligned L P) : (∀ p, ¬L p) ↔ ∀ p, ¬P p := by
  obtain ⟨r,l,h⟩ := a
  have eq := E.absolute_empty r l.1 h.1
  rw [← not_exists,← not_exists]
  exact (not_congr (exists_congr l.2)).trans (eq.trans (not_congr (exists_congr h.2).symm))

end Inclusion
end IU8111DC
