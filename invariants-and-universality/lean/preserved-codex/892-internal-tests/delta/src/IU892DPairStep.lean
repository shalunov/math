import IU892DPairAppend

/-! One step of the internal sequence of enumerations. Decode one
natural into a previous index and the digit to append. The operator
is defined even on lists of scripts of varying lengths. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Pairing
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w d t u J X Y k y z n m : M}

def Emit (J X k y : M) : Prop :=
  ∃ p i b x n, Get J k p ∧ OP p i b ∧ Get X i x ∧ Graph x n ∧ Extend y x n b

theorem emitD (J X k y : α) :
    D fun e : α → M => Emit (e J) (e X) (e k) (e y) := by
  unfold Emit
  apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply D.Get; apply D.conj; apply D.OP; apply D.conj; apply D.Get
  apply D.conj; apply D.Graph; apply extendD

theorem emit_unique (Z : ZF M) (hJ : MapTo J w d) (hX : MapTo X w t)
    (hy : Emit J X k y) (hz : Emit J X k z) : y = z := by
  obtain ⟨p,i,b,x,n,hp,ep,hx,hn,he⟩ := hy
  obtain ⟨q,j,c,a,m,hq,eq,ha,hm,hf⟩ := hz
  have e := hJ.single hq hp
  subst q
  obtain ⟨rfl,rfl⟩ := ep.inj eq
  have e := hX.single ha hx
  subst a
  have e := hm.dom_eq Z hn
  subst m
  exact Z.ext fun s => (he s).trans (hf s).symm

theorem emits (Z : ZF M) (hw : Omega w) (ht : Scripts t w)
    (hd : ProductOf d w w) (hJ : MapTo J w d) (hX : MapTo X w t) (hk : k ∈ₘ w) :
    ∃! y, y ∈ₘ t ∧ Emit J X k y := by
  obtain ⟨p,hp⟩ := hJ.total hk
  obtain ⟨i,b,hi,hb,ep⟩ := (hd p).mp (hJ.range hp)
  obtain ⟨x,hx⟩ := hX.total hi
  obtain ⟨n,hn,ex⟩ := (ht x).mp (hX.range hx)
  obtain ⟨m,hm⟩ := Z.succ n
  obtain ⟨y,he⟩ := extend Z x n b
  have hy : Emit J X k y := ⟨p,i,b,x,n,hp,ep,hx,ex.1,he⟩
  exact ⟨y,⟨(ht y).mpr ⟨m,hw.1.2 n m hn hm,extend_map Z ex hb hm he⟩,hy⟩,
    fun _ h => emit_unique Z hJ hX h.2 hy⟩

def Advance (J X Y : M) : Prop :=
  ∀ k y, Get Y k y → Emit J X k y

theorem advanceD (J X Y : α) :
    D fun e : α → M => Advance (e J) (e X) (e Y) := by
  unfold Advance
  apply D.all; apply D.all; apply D.imp; apply D.Get; apply emitD

theorem advance (Z : ZF M) (hw : Omega w) (ht : Scripts t w) (hu : PowerOf u w t)
    (hd : ProductOf d w w) (hJ : MapTo J w d) :
    ∃ F, MapTo F u u ∧ ∀ X Y, Get F X Y → Advance J X Y := by
  refine Z.makeMap u u (fun e => Advance (e (par J)) (e fstV) (e sndV)) (by apply advanceD) ?_
  intro X hX
  have hx := (hu X).mp hX
  obtain ⟨Y,hY,hy⟩ := Z.makeMap w t
    (fun e => Emit (e (par J)) (e (par X)) (e fstV) (e sndV))
    (by apply emitD) (fun _ hk => emits Z hw ht hd hJ hx hk)
  refine ⟨Y,⟨(hu Y).mpr hY,hy⟩,?_⟩
  rintro Y' ⟨hY',hy'⟩
  exact Z.mapExt ((hu Y').mp hY').1 hY.1
    (fun i _ a b ha hb => emit_unique Z hJ hx (hy' i a ha) (hy i b hb))

def Level (X n w : M) : Prop :=
  ∀ x, (∃ i, Get X i x) ↔ MapTo x n w

theorem levelD (X n w : α) :
    D fun e : α → M => Level (e X) (e n) (e w) := by
  unfold Level
  apply D.all; apply D.iff; apply D.ex; apply D.Get; apply D.MapTo

theorem level_step (Z : ZF M) (hd : ProductOf d w w) (hJ : MapTo J w d)
    (onto : ∀ p, p ∈ₘ d → ∃ k, Get J k p)
    (hX : MapTo X w t) (hY : MapTo Y w t) (ha : Advance J X Y)
    (h : Level X n w) (hm : Succ m n) : Level Y m w := by
  intro y
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨p,i,b,x,l,hp,ep,hx,hl,he⟩ := ha k y hk
    obtain ⟨i',b',_,hb,ep'⟩ := (hd p).mp (hJ.range hp)
    obtain ⟨rfl,rfl⟩ := ep.inj ep'
    have hn := (h x).mp ⟨i,hx⟩
    have e := hl.dom_eq Z hn.1
    subst l
    exact extend_map Z hn hb hm he
  · intro hy
    obtain ⟨x,b,hx,hb,he⟩ := unextend Z hy hm
    obtain ⟨i,hi⟩ := (h x).mpr hx
    obtain ⟨p,ep⟩ := Z.op i b
    obtain ⟨k,hk⟩ := onto p (hd.get (hX.1.domain hi) hb ep)
    obtain ⟨a,ha'⟩ := hY.total (hJ.1.domain hk)
    have hEmit : Emit J X k y := ⟨p,i,b,x,n,hk,ep,hi,hx.1,he⟩
    have e := emit_unique Z hJ hX (ha k a ha') hEmit
    exact ⟨k,e ▸ ha'⟩

#check level_step
#print axioms emitD
#print axioms emit_unique
#print axioms emits
#print axioms advanceD
#print axioms advance
#print axioms levelD
#print axioms level_step
end IU.SmallTests.Pairing
