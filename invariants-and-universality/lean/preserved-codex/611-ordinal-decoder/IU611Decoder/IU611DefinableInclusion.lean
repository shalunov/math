import IU611ClosureGraph

/-! First-order presentation of the inclusion of a relative constructible
class. This allows outer Separation to reason about inner formula codes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable {N : Sets.{u}} [zm : ZF M] [zn : ZF N] {j : Inclusion N M}
variable {a b c d i n p q r s t v w x y : N.obj}
variable {A B C F G I K P Q R S T V W X Y : M.obj}

def RelUp (j : Inclusion N M) (L : N.obj → N.obj → Prop) (X Y : M.obj) :=
  ∃ x y, j.up x = X ∧ j.up y = Y ∧ L x y

def Transparent (j : Inclusion N M) :=
  ∀ L, DefRel N L → DefRel M (RelUp j L)

theorem transparentInc (ha : M.isTrans A) : Transparent (inc ha) := by
  rintro R ⟨p,s,h⟩
  let e := fun i => (inc ha).up (s i)
  let P := fun X Y => Inner M A X ∧ Inner M A Y ∧ InL M A p (push Y (push X e))
  have defn : DefRel M P := by
    apply D.binary
    unfold P
    apply D.and (D.inner (Context.constant _ _) (there root))
    apply D.and (D.inner (Context.constant _ _) here)
    refine D.eval (E:=(Context.base M).plus) (s:=fun x => push x.2 (push x.1 e)) (Context.constant _ A) ?_ p
    rintro (_|_|i)
    · exact here
    · exact there root
    exact Context.constant _ _
  have eq : P = RelUp (inc ha) R := by
    funext X Y
    apply propext
    constructor
    · rintro ⟨hx,hy,k⟩
      exact ⟨⟨_,hx⟩,⟨_,hy⟩,rfl,rfl,(h _ _).mp ((upTwo ha s p _ _).mpr k)⟩
    rintro ⟨x,y,rfl,rfl,k⟩
    exact ⟨x.property,y.property,(upTwo ha s p _ _).mp ((h _ _).mpr k)⟩
  exact eq ▸ defn

omit zm zn in
theorem RelUp.spec {L : N.obj → N.obj → Prop} :
    RelUp j L (j.up x) (j.up y) ↔ L x y := by
  constructor
  · rintro ⟨_,_,e,f,k⟩
    obtain rfl := j.injective e
    obtain rfl := j.injective f
    exact k
  exact fun k => ⟨_,_,rfl,rfl,k⟩

theorem stackUp (hb : Stacks N a b) (hB : Stacks M (j.up a) B)
    (hs : N.mem s b) : M.mem (j.up s) B := by
  apply (hB _).mpr
  rw [←j.omega]
  exact j.mapUp ((hb _).mp hs)

theorem natDown (h : M.mem I M.omega) (j : Inclusion N M) :
    ∃ i, N.mem i N.omega ∧ j.up i = I := by
  rw [←j.omega] at h
  exact (j.members ..).mp h

theorem pushesUp (h : Pushes N x s t) (ms : N.Map s N.omega a) :
    Pushes M (j.up x) (j.up s) (j.up t) := by
  refine ⟨by rw [←j.empty,j.edge];exact h.1,?_⟩
  rintro i hi' _ rfl y hy
  obtain ⟨i,hi,rfl⟩ := natDown hi' j
  rw [(val (j.graphUp (graph ms)) hy).2,j.evaluate (graph ms) hi,←j.succ,j.edge]
  exact h.2 _ hi _ rfl _ (ms.2 _ hi).2

theorem pushUnique (ms : M.Map S M.omega A) (mt : M.Map T M.omega A) (mv : M.Map V M.omega A)
    (h : Pushes M X S T) (k : Pushes M X S V) : T = V := by
  apply graphExt (graph mt) (graph mv)
  intro i hi₀
  rcases pred hi₀ with rfl|⟨_,hi,rfl⟩
  · rw [h.zero mt,k.zero mv]
  rw [h.next ms mt hi,k.next ms mv hi]

theorem pushDown (hb : Stacks N a b) (hB : Stacks M (j.up a) B) (hs : N.mem s b)
    (ht : M.mem T B) (p : Pushes M (j.up x) (j.up s) T) :
    ∃ t, N.mem t b ∧ Pushes N x s t ∧ j.up t = T := by
  have mt := (hB _).mp ht
  have ms := (hb _).mp hs
  obtain ⟨t,m,l⟩ := prepend ms (j.mem.mp (p.member mt))
  have h := (hb _).mpr m
  exact ⟨_,h,l,pushUnique ((hB _).mp (stackUp hb hB hs)) ((hB _).mp (stackUp hb hB h))
    mt (pushesUp l ms) p⟩

end IU611.L
