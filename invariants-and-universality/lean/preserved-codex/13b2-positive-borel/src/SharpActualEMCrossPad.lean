import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U W R B n m a b x y z w x' y' z' w' : V.obj}

/-- Replace the two values at a common internal coordinate. Every
entry before that coordinate is unchanged, even on the extra rows. -/
private theorem crossPut (mw : V.mem m V.omega)
    (am : V.Map a V.omega U) (bm : V.Map b V.omega W)
    (row : sharpEMCrossRow V R B n a b)
    (px : V.mem x U ∧ V.mem x' W ∧ V.atPair R x x') :
    ∃ c d, V.Map c V.omega U ∧ V.Map d V.omega W ∧ sharpEMCrossRow V R B n c d ∧
      (∀ h, V.mem h m → V.app a h = V.app c h) ∧
      (∀ h, V.mem h m → V.app b h = V.app d h) ∧ V.app c m = x ∧ V.app d m = x' := by
  obtain ⟨F,_,_,_,f⟩ := sharp_actual_em_replace_at am mw (X := U) (fun _ h => h)
  obtain ⟨D,_,_,_,g⟩ := sharp_actual_em_replace_at bm mw (X := W) (fun _ h => h)
  obtain ⟨cm,cv,co⟩ := f x px.1
  obtain ⟨dm,dv,do'⟩ := g x' px.2.1
  have ne (h) (hm : V.mem h m) : h ≠ m := fun e => IU16410.not_self V _ (e ▸ hm)
  refine ⟨_,_,cm,dm,?_,fun h hm => (co h (V.omega_ord.1 _ mw _ hm) (ne h hm)).symm,
    fun h hm => (do' h (V.omega_ord.1 _ mw _ hm) (ne h hm)).symm,cv,dv⟩
  intro h hw
  by_cases eq : h = m
  · rw [eq,cv,dv]
    exact .inl px.2.2
  rw [co _ hw eq,do' _ hw eq]
  exact row _ hw

private def CrossPad (V : ZFCModel.{0}) (U W R B n : V.obj) (l r : Nat → V.obj) :=
  ∀ m a b, V.mem m V.omega → V.Map a V.omega U → V.Map b V.omega W →
    sharpEMCrossRow V R B n a b →
    ∃ c d, V.Map c V.omega U ∧ V.Map d V.omega W ∧ sharpEMCrossRow V R B n c d ∧
      (∀ h, V.mem h m → V.app a h = V.app c h) ∧
      (∀ h, V.mem h m → V.app b h = V.app d h) ∧
      ∃ t : Nat → V.obj, (∀ j, V.mem (t j) V.omega) ∧
        (∀ j, V.app c (t j) = l j) ∧ (∀ j, V.app d (t j) = r j)

private theorem crossPadConst (pw : V.mem w U ∧ V.mem w' W ∧ V.atPair R w w') :
    CrossPad V U W R B n (V.env w) (V.env w') := by
  intro m a b mw am bm row
  obtain ⟨c,d,cm,dm,cd,ac,bd,cw,dw⟩ := crossPut mw am bm row pw
  exact ⟨c,d,cm,dm,cd,ac,bd,V.env m,fun _ => mw,fun _ => cw,fun _ => dw⟩

private theorem crossPadCons {l r : Nat → V.obj}
    (px : V.mem x U ∧ V.mem x' W ∧ V.atPair R x x')
    (tail : CrossPad V U W R B n l r) :
    CrossPad V U W R B n (push x l) (push x' r) := by
  intro m a b mw am bm row
  obtain ⟨e,f,em,fm,ef,ae,bf,ex,fx⟩ := crossPut mw am bm row px
  obtain ⟨c,d,cm,dm,cd,ec,fd,t,tw,ct,dt⟩ :=
    tail _ e f (V.laws.infinity.1.2 _ mw) em fm ef
  have ms := (V.mem_succ m m).mpr (.inr rfl)
  refine ⟨c,d,cm,dm,cd,fun h hm => (ae _ hm).trans (ec _ ((V.mem_succ _ _).mpr (.inl hm))),
    fun h hm => (bf _ hm).trans (fd _ ((V.mem_succ _ _).mpr (.inl hm))),push m t,?_,?_,?_⟩
  · rintro (_|j)
    · exact mw
    · exact tw j
  · rintro (_|j)
    · exact (ec _ ms).symm.trans ex
    · exact ct j
  · rintro (_|j)
    · exact (fd _ ms).symm.trans fx
    · exact dt j

/-- Place four related pairs at m through the third successor of m.
The last parameter is reused for every further external slot. -/
theorem sharp_actual_em_cross_pad (mw : V.mem m V.omega)
    (am : V.Map a V.omega U) (bm : V.Map b V.omega W) (row : sharpEMCrossRow V R B n a b)
    (px : V.mem x U ∧ V.mem x' W ∧ V.atPair R x x')
    (py : V.mem y U ∧ V.mem y' W ∧ V.atPair R y y')
    (pz : V.mem z U ∧ V.mem z' W ∧ V.atPair R z z')
    (pw : V.mem w U ∧ V.mem w' W ∧ V.atPair R w w') :
    ∃ c d, V.Map c V.omega U ∧ V.Map d V.omega W ∧ sharpEMCrossRow V R B n c d ∧
      (∀ h, V.mem h m → V.app a h = V.app c h) ∧
      (∀ h, V.mem h m → V.app b h = V.app d h) ∧
      ∃ t : Nat → V.obj, (∀ j, V.mem (t j) V.omega) ∧
        (∀ j, V.app c (t j) = push x (push y (push z (V.env w))) j) ∧
        (∀ j, V.app d (t j) = push x' (push y' (push z' (V.env w'))) j) :=
  crossPadCons px (crossPadCons py (crossPadCons pz (crossPadConst pw))) m a b mw am bm row

end IU13B2.Dyadic.InternalTree.Loom
