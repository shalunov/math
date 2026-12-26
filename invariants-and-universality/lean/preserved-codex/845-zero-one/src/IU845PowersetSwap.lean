import IU845PositiveRows
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}
variable {i j k l m n f g p q u v t r s A B C D' H F R J K X T U Y : V}
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 5000000


namespace ZF
variable (h : ZF z w)
include h

/-- The two orders on the *same* internal powerset. The only relation
parameter is the original internal graph. No regularity premise is needed. -/
theorem nullSwap845 (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (pm : prob z w (allY C) C m) (pn : prob z w (allY C) C n)
    (rows : ∀ x, e x C → ∃ b, G n b z ∧ ∀ y, e y C → G K x y → e y b) :
    ∃ E, G n E z ∧ ∀ y, e y C → ¬e y E → ∃ b, G m b z ∧ ∀ x, e x C → G K x y → e x b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,ig,_⟩ := h.opNatPair
  obtain ⟨j,nj,sj⟩ := h.next h.2.1.1
  have ij : z ≠ j := by
    intro eq
    have zj := (sj z).mpr (.inr rfl)
    exact h.empty z (eq.symm ▸ zj)
  obtain ⟨R,jr⟩ := h.weaveAt845 cantor ig z j
  obtain ⟨s,js⟩ := h.weaveAt845 cantor ig j z
  obtain ⟨p,ip⟩ := h.iterated845 ad cantor pm pn jr.1
  obtain ⟨q,iq⟩ := h.iterated845 ad cantor pn pm js.1
  have pq := h.interchange845 ad cantor pm pn ig ij jr js ip iq
  obtain ⟨A,pa⟩ := h.sep C
    (fun t => ∃ x y, e x C ∧ e y C ∧ G K x y ∧ ev845 R x y t) (by fm)
  have ac : sub A C := fun _ ta => ((pa _).mp ta).1
  have zero : mass h p A = 0 := by
    apply h.iterNull845 ad cantor pm pn ip ac
    obtain ⟨F,rf,_⟩ := h.rowsAt845 pn.1 R A
    refine ⟨F,rf,?_⟩
    intro x xc
    obtain ⟨b,bz,cov⟩ := rows x xc
    obtain ⟨a,sa⟩ := h.sliceAt845 C R A x
    rw [h.sliceVal845 pn.1 rf xc sa]
    have ab : sub a b := by
      intro y ya
      obtain ⟨yc,t,et,ta⟩ := (sa y).mp ya
      obtain ⟨u,v,uc,vc,uv,ev⟩ := ((pa t).mp ta).2
      have tx := (jr.2 _ _ _ xc yc).mp et
      have tu := (jr.2 _ _ _ uc vc).mp ev
      have ux := h.weaveInj845 cantor ig h.2.1.1 ij uc xc tu tx
      have vy := h.weaveInj845 cantor ig nj ij.symm vc yc (weaveRev845 tu) (weaveRev845 tx)
      exact cov y yc (ux ▸ vy ▸ uv)
    have eq : mass h n b = 0 := Mass.ext (h.valMass pn.1 bz)
    exact le_antisymm ((h.massMono pn.1 ab (pn.1.1.typed bz).1).trans eq.le) (Mass.nn _)
  obtain ⟨F,rf,_⟩ := h.rowsAt845 pm.1 s A
  have fu := h.rowsUnit845 pm rf
  obtain ⟨u,wu⟩ := h.weight845 ad cantor pn.1 fu
  rw [pq,iq.2 _ ac _ _ rf wu] at zero
  obtain ⟨E,ec,ez,good⟩ := h.strict845 pn fu wu zero
  have gE := h.atMass pn.1 ec
  rw [ez,Mass.zeroVal] at gE
  refine ⟨E,gE,?_⟩
  intro y yc ny
  obtain ⟨b,sb⟩ := h.sliceAt845 C s A y
  have gz := h.atMass pm.1 sb.subset
  rw [← h.sliceVal845 pm.1 rf yc sb,good y yc ny,Mass.zeroVal] at gz
  refine ⟨b,gz,?_⟩
  intro x xc xy
  obtain ⟨t,et,tc⟩ := h.evAt845 jr.1 xc yc
  have rev := (js.2 _ _ _ yc xc).mpr (weaveRev845 ((jr.2 _ _ _ xc yc).mp et))
  exact (sb _).mpr ⟨xc,t,rev,(pa _).mpr ⟨tc,x,y,xc,yc,xy,et⟩⟩

end ZF
end
end IU842
