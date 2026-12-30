import SharpActualEMSupportedCuts
import SharpRelativeParameterized
import SharpRelativization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpTermTaggedWord (V : ZFCModel.{0}) (W moving fixed : V.obj) : Prop :=
  ∀ z, V.mem z W ↔
    (∃ i, V.mem i moving ∧ z = V.ordered V.empty i) ∨
    (∃ x, V.mem x fixed ∧ z = V.ordered (V.succ V.empty) x)

/-- The internally coded assignment literally shifts only movement addresses.
The fixed ordinal and set parameter slots are not reselected. -/
theorem sharp_actual_term_assignment_exists {Key I Fixed U word Move : V.obj}
    (key : sharpTermTaggedWord V Key I Fixed) (wm : V.Map word V.omega Key)
    (mm : V.Map Move I U) (fu : V.sub Fixed U) :
    ∃ A, V.Map A V.omega U ∧
      (∀ n i, V.mem n V.omega → V.mem i I → V.atPair word n (V.ordered V.empty i) →
        V.app A n = V.app Move i) ∧
      (∀ n x, V.mem n V.omega → V.mem x Fixed →
        V.atPair word n (V.ordered (V.succ V.empty) x) → V.app A n = x) := by
  let z := V.empty
  let o := V.succ z
  have distinct : z ≠ o := (V.succ_ne z).symm
  let p (n x : V.obj) :=
    (∃ i, V.mem i I ∧ V.atPair word n (V.ordered z i) ∧ V.atPair Move i x) ∨
    (V.mem x Fixed ∧ V.atPair word n (V.ordered o x))
  let env := push word (push Move (push I (push Fixed (push z (V.env o)))))
  let form (s : Nat → V.obj) :=
    (∃ i, V.mem i (s 4) ∧ V.atPair (s 2) (s 0) (V.ordered (s 6) i) ∧ V.atPair (s 3) i (s 1)) ∨
    (V.mem (s 1) (s 5) ∧ V.atPair (s 2) (s 0) (V.ordered (s 7) (s 1)))
  have fd : V.D form := by
    unfold form
    apply D.either
    · apply D.some
      apply D.both (D.atom V 0 5)
      apply D.both
      · have d : V.D (fun s => ∃ u, u = V.ordered (s 7) (s 0) ∧ V.atPair (s 3) (s 1) u) :=
          D.some ((D.orderedEq V 0 8 1).both (D.atPair V 4 2 0))
        exact D.congr d (fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩)
      · exact D.atPair V 4 0 2
    · apply D.both (D.atom V 1 5)
      have d : V.D (fun s => ∃ u, u = V.ordered (s 7) (s 1) ∧ V.atPair (s 2) (s 0) u) :=
        D.some ((D.orderedEq V 0 8 2).both (D.atPair V 3 1 0))
      exact D.congr d (fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩)
  obtain ⟨φ,fφ⟩ := fd
  let moveSlots : Nat → Nat := fun
    | 0 => 0 | 1 => 1 | n+2 => n+5
  have fd' : V.D (fun w => form (push (w 0) (push (w 1) (fun i => w (i+5))))) := by
    refine ⟨sharpRename moveSlots φ,fun w => ?_⟩
    have e : w ∘ moveSlots = push (w 0) (push (w 1) (fun i => w (i+5))) := by
      funext n
      rcases n with _|_|n <;> rfl
    exact (sharp_rename V.mem _ _ _).trans ((fφ _).trans (e ▸ Iff.rfl))
  obtain ⟨R,rr⟩ := V.relate V.omega U env form fd' 
  change V.Rel V.omega U R p at rr
  have uniq (n x y : V.obj) (hx : p n x) (hy : p n y) : y = x := by
    rcases hx with ⟨i,_,wi,ix⟩|⟨_,wx⟩ <;> rcases hy with ⟨j,_,wj,jy⟩|⟨_,wy⟩
    · have ij := (ordered_inj (M := V) ((map_at wm wi).symm.trans (map_at wm wj))).2
      subst j
      exact (map_at mm jy).symm.trans (map_at mm ix)
    · exact (distinct ((ordered_inj (M := V) ((map_at wm wi).symm.trans (map_at wm wy))).1)).elim
    · exact (distinct ((ordered_inj (M := V) ((map_at wm wj).symm.trans (map_at wm wx))).1)).elim
    · exact ((ordered_inj (M := V) ((map_at wm wy).symm.trans (map_at wm wx))).2)
  obtain ⟨rm,rp⟩ := rr.map (fun n nn => by
    obtain ⟨nk,wn⟩ := wm.2 n nn
    rcases (key _).mp nk with ⟨i,ii,ei⟩|⟨x,xf,ex⟩
    · obtain ⟨iu,im⟩ := mm.2 i ii
      have pr : p n (V.app Move i) := .inl ⟨i,ii,ei ▸ wn,im⟩
      exact ⟨_,iu,pr,fun y _ py => uniq _ _ _ pr py⟩
    · have pr : p n x := .inr ⟨xf,ex ▸ wn⟩
      exact ⟨x,fu _ xf,pr,fun y _ py => uniq _ _ _ pr py⟩)
  exact ⟨R,rm,fun n i nn ii e => (uniq _ _ _ (rp n nn) (.inl ⟨i,ii,e,(mm.2 i ii).2⟩)).symm,
    fun n x nn xf e => (uniq _ _ _ (rp n nn) (.inr ⟨xf,e⟩)).symm⟩


theorem sharp_em_register_trichotomy {a b : V.obj} (oa : V.Ordinal a) (ob : V.Ordinal b) :
    a = b ∨ V.mem a b ∨ V.mem b a := by
  obtain ⟨N,r⟩ := V.cut b (V.env a) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x N ↔ V.mem x b ∧ ¬ V.mem x a at r
  by_cases h : N = V.empty
  · have s : V.sub b a := fun x xb => Classical.byContradiction fun no =>
      V.laws.empty_spec x (h ▸ (r _).mpr ⟨xb,no⟩)
    exact (sharp_em_transitive_subordinal ob.1 oa s).elim (fun e => .inl e.symm) (fun m => .inr (.inr m))
  obtain ⟨x,xn,min⟩ := V.laws.foundation N h
  obtain ⟨xb,xa⟩ := (r _).mp xn
  have sub : V.sub x a := fun y yx => Classical.byContradiction fun no =>
    min y yx ((r _).mpr ⟨ob.1 _ xb _ yx,no⟩)
  rcases sharp_em_transitive_subordinal (ord_mem ob xb).1 oa sub with e|m
  · exact .inr (.inl (e ▸ xb))
  · exact (xa m).elim

end IU13B2.Dyadic.InternalTree.Loom
