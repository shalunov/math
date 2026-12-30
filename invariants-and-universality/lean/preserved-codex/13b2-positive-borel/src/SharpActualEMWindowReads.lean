import SharpActualEMSilverWindow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P J : V.obj → Prop}
  {A b r L Y Z i F a j U : V.obj}

/-- Put the moving value at k, keep all later entries of the window
and fill the other slots with the mark. Only the retained entries
of Z need to lie in U. -/
private theorem windowAssignment {n k x : V.obj} (zm : V.Map Z n i)
    (au : V.mem A U) (xu : V.mem x U)
    (zu : ∀ l, V.mem l n → V.mem k l → V.mem (V.app Z l) U) :
    ∃ g, V.Map g V.omega U ∧ ∀ l, V.mem l V.omega →
      (l = k → V.app g l = x) ∧
      (V.mem l n ∧ V.mem k l → V.app g l = V.app Z l) ∧
      (l ≠ k → ¬ (V.mem l n ∧ V.mem k l) → V.app g l = A) := by
  obtain ⟨R,rel⟩ := V.relate V.omega U (push k (push x (push n (push Z (V.env A)))))
    (fun w => (w 0 = w 2 → w 1 = w 3) ∧
      (V.mem (w 0) (w 4) ∧ V.mem (w 2) (w 0) → V.atPair (w 5) (w 0) (w 1)) ∧
      (¬ w 0 = w 2 → ¬ (V.mem (w 0) (w 4) ∧ V.mem (w 2) (w 0)) → w 1 = w 6))
    (by int16410)
  change V.Rel V.omega U R (fun l y => (l = k → y = x) ∧
    (V.mem l n ∧ V.mem k l → V.atPair Z l y) ∧
    (¬ l = k → ¬ (V.mem l n ∧ V.mem k l) → y = A)) at rel
  obtain ⟨g,gm,read⟩ := select rel (fun l _ => by
    by_cases eq : l = k
    · subst l
      exact ⟨x,xu,fun _ => rfl,fun h => (IU16410.not_self V k h.2).elim,
        fun ne => (ne rfl).elim⟩
    by_cases active : V.mem l n ∧ V.mem k l
    · exact ⟨_,zu l active.1 active.2,fun e => (eq e).elim,
        fun _ => (zm.2 _ active.1).2,fun _ no => (no active).elim⟩
    exact ⟨A,au,fun e => (eq e).elim,fun h => (active h).elim,fun _ _ => rfl⟩)
  refine ⟨g,gm,fun l lw => ?_⟩
  obtain ⟨atK,later,other⟩ := read l lw
  exact ⟨atK,fun h => (map_at zm (later h)).symm,other⟩

/-- Both assignments read the entire suffix from k onwards even when
n is nonstandard. No earlier tuple value is required in the window. -/
theorem SharpEMJointWindow.reads {n k s t u : V.obj}
    (win : SharpEMJointWindow V A P J b n r L Y Z i F a)
    (nw : V.mem n V.omega) (kn : V.mem k n) (jj : J j) (ij : V.mem i j)
    (au : V.mem A U)
    (ls : sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) u n s)
    (lt : sharpEMFrameLater V U (fun z => P z ∧ V.mem z j) u n t)
    (sy : V.mem (V.app s k) Y) (ty : V.mem (V.app t k) Y)
    (same : ∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h)
    (fixed : ∀ h, V.mem h n → V.mem k h → V.app s h = V.app Z h) :
    ∃ g h, V.Map g V.omega U ∧ V.Map h V.omega U ∧
      (∀ l, V.mem l V.omega → sharpEMFrameVaries V A u n s t (V.app g l) (V.app h l)) ∧
      (∀ l, V.mem l n → ¬ V.mem l k → V.app g l = V.app s l ∧ V.app h l = V.app t l) ∧
      sharpEMWindowCovers V A J b n Y Z i j (V.app s k) (V.app t k) g h := by
  have zu (l : V.obj) (ln : V.mem l n) (kl : V.mem k l) : V.mem (V.app Z l) U :=
    fixed l ln kl ▸ (ls.1.2 _ ln).1
  obtain ⟨g,gm,gr⟩ := windowAssignment win.fixedMap au (ls.1.2 _ kn).1 zu
  obtain ⟨h,hm,hr⟩ := windowAssignment win.fixedMap au (lt.1.2 _ kn).1 zu
  have read (l : V.obj) (ln : V.mem l n) (lk : ¬ V.mem l k) :
      V.app g l = V.app s l ∧ V.app h l = V.app t l := by
    have lw := V.omega_ord.1 _ nw _ ln
    rcases (ord_mem V.omega_ord nw).2.2 _ _ ln kn with eq|earlier|later
    · subst l
      exact ⟨(gr _ lw).1 rfl,(hr _ lw).1 rfl⟩
    · exact (lk earlier).elim
    have ne : l ≠ k := fun e => IU16410.not_self V _ (e ▸ later)
    have eq := (fixed _ ln later).symm
    exact ⟨((gr _ lw).2.1 ⟨ln,later⟩).trans eq,
      ((hr _ lw).2.1 ⟨ln,later⟩).trans (eq.trans (same _ ln ne))⟩
  refine ⟨g,h,gm,hm,?_,read,jj,ij,sy,ty,?_⟩
  · intro l lw
    by_cases eq : l = k
    · subst l
      exact .inr ⟨k,kn,((gr _ lw).1 rfl).symm,((hr _ lw).1 rfl).symm⟩
    by_cases active : V.mem l n ∧ V.mem k l
    · have ez := fixed _ active.1 active.2
      exact .inr ⟨l,active.1,ez.trans ((gr _ lw).2.1 active).symm,
        (same _ active.1 eq).symm.trans (ez.trans ((hr _ lw).2.1 active).symm)⟩
    have ga := (gr _ lw).2.2 eq active
    exact .inl ⟨ga.trans ((hr _ lw).2.2 eq active).symm,.inl ga⟩
  · intro l lw
    by_cases eq : l = k
    · exact .inr ⟨(gr _ lw).1 eq,(hr _ lw).1 eq⟩
    by_cases active : V.mem l n ∧ V.mem k l
    · have gz := (gr _ lw).2.1 active
      exact .inl ⟨gz.trans ((hr _ lw).2.1 active).symm,.inr (.inr ⟨l,active.1,gz⟩)⟩
    have ga := (gr _ lw).2.2 eq active
    exact .inl ⟨ga.trans ((hr _ lw).2.2 eq active).symm,.inl ga⟩

end IU13B2.Dyadic.InternalTree.Loom
