import ModelTrace

/-! Reflecting the upper bound on the old power set. We use well-foundedness
of the internal order. No equation for the size of the old power set,
nor a cardinal-preservation rule for externally computed successors, is
assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
universe u
namespace IU16410.ModelTrace
open NameProof Cardinal Ordinal

variable {E : CohenExtension.{u}} {A B : E.ground.obj}

def before (M : ZFCModel.{u}) (a : M.obj) (x y : Members M a) := M.mem x.val y.val

theorem Full.wf (h : Full E A) : WellFounded (before E.ground A) := by
  obtain ⟨a,ha,he⟩ := h {x | ¬ Acc (before E.ground A) x}
  refine ⟨fun x => ?_⟩
  by_contra hn
  have hne : a ≠ E.extension.empty := by
    intro e
    have hmem := (he x).mp hn
    rw [e] at hmem
    exact E.extension.laws.empty_spec _ hmem
  obtain ⟨z,hz,hmin⟩ := E.extension.laws.foundation _ hne
  obtain ⟨i,hi,rfl⟩ := (E.membership _ _).mp (ha _ hz)
  apply (show ¬ Acc (before E.ground A) ⟨i,hi⟩ from (he ⟨i,hi⟩).mpr hz)
  constructor
  intro y hy
  by_contra hny
  exact hmin _ ((lift_mem E _ _).mpr hy) ((he y).mp hny)

variable {M : ZFCModel.{u}} {a b : M.obj}

theorem sub_mk (h : M.sub a b) : #(Members M a) ≤ #(Members M b) := by
  let f : Members M a → Members M b := fun x => ⟨_,h _ x.property⟩
  exact mk_le_of_injective (f := f)
    (fun _ _ eq => Subtype.ext (congrArg (fun z : Members M b => z.val) eq))

theorem below_next (hn : M.Next a b) (wf : WellFounded (before M b))
    (x : Members M b) : #(Members M x.val) ≤ #(Members M a) := by
  induction x using wf.induction with
  | h x ih =>
    have ho := hn.1.1
    have hx := x.property
    have htrans := ho.2.1 _ hx
    have hsub := ho.1 _ hx
    have hord : M.Ordinal x.val := ⟨htrans,fun i hi => ho.2.1 _ (hsub _ hi),
      fun i j hi hj => ho.2.2 i j (hsub _ hi) (hsub _ hj)⟩
    by_cases hcard : M.Card x.val
    · rcases ho.2.2 _ _ hx hn.2.1 with he|he|he
      · rw [he]
      · exact sub_mk (M := M) (ho.2.1 _ hn.2.1 _ he)
      · rcases hn.2.2 _ hcard he with h|h
        · exact (not_self M x.val (Eq.mp (congrArg (M.mem x.val) h) hx)).elim
        · exact (noCycle (M := M) hx h).elim
    · obtain ⟨i,hi,he⟩ : ∃ i, M.mem i x.val ∧ M.Equinum i x.val := by
        by_contra hh
        exact hcard ⟨hord,fun i hi he => hh ⟨i,hi,he⟩⟩
      exact (internal_mk (M := M) he).symm.trans_le (ih ⟨i,hsub _ hi⟩ hi)

theorem next_bound (hn : M.Next a b) (wf : WellFounded (before M b)) :
    #(Members M b) ≤ Order.succ #(Members M a) := by
  let r := before M b
  let _ : IsWellOrder (Members M b) r := {
    trichotomous := fun x y hxy hyx => Subtype.ext
      ((hn.1.1.2.2 _ _ x.property y.property).resolve_right
        (fun h => h.elim hxy hyx))
    wf := wf }
  have bound : type r ≤ (Order.succ #(Members M a)).ord := by
    by_contra! h
    obtain ⟨x,hx⟩ := typein_surj r h
    have hle : #{y // r y x} ≤ #(Members M x.val) := by
      let f : {y // r y x} → Members M x.val := fun y => ⟨y.val.val,y.property⟩
      exact mk_le_of_injective (f := f)
        (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun w : Members M x.val => w.val) eq)))
    rw [← card_typein,hx,card_ord] at hle
    exact (Order.lt_succ _).not_ge (hle.trans (below_next hn wf x))
  simpa only [card_type,card_ord] using card_le_card bound

end IU16410.ModelTrace
