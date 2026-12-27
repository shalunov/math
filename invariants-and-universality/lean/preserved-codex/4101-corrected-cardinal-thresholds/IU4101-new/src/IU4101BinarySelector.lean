import IU4101LadderInvariant
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def RealRelation (w X U : V) :=
  (∀ p, p ∈ U → ∃ x r, x ∈ X ∧ graph r (el w) Bits ∧ pair p x r) ∧
  ∀ x, x ∈ X → ∃ r, val U x r

/-- Continuous selection into binary sequences, with continuity
tested on individual bits. The input relation is an actual set. -/
def BitChoice (w X D U : V) := ∃ A s,
  Core w X D A ∧ graph s (el A) (fun r => graph r (el w) Bits) ∧
  (∀ x r, val s x r → val U x r) ∧
  ∀ x r n b, val s x r → val r n b → ∃ j, j ∈ w ∧ row D j x ∧
    ∀ y t, val s y t → row D j y → val t n b

def Encodes (S f U : V) := ∀ x r, val U x r ↔ ∃ y, val S x y ∧ val f y r

theorem encodeRelation (H : ZF V) {w C z c f X S : V}
    (iso : Iso C z c f) (base : ∀ x, row C z x ↔ graph x (el w) Bits)
    (full : FullRelation X C c S) : ∃ U, RealRelation w X U ∧ Encodes S f U := by
  obtain ⟨Y,m⟩ := internalRange H iso.1 iso.2.2
  obtain ⟨D,k⟩ := pairBound H X Y
  have ty (x y : V) (v : val S x y) : x ∈ X ∧ row C c y := by
    obtain ⟨p,hp,q⟩ := v
    obtain ⟨a,b,l,r,u⟩ := full.1 p hp
    obtain ⟨rfl,rfl⟩ := pairInj q u
    exact ⟨l,r⟩
  let test := fun p : V => ∃ x r y, pair p x r ∧ val S x y ∧ val f y r
  obtain ⟨U,t⟩ := sep H D test
    (ex (ex (ex (both (pairF 3 2 1) (both (valF 4 2 0) (valF 5 0 1))))))
    (push S fun _ => f) (by intro; simp only [test,exS,andS,pairS,valS,push])
  have enc : Encodes S f U := by
    intro x r
    constructor
    · rintro ⟨p,hp,q⟩
      obtain ⟨_,a,b,y,v,l,u⟩ := (t p).mp hp
      obtain ⟨rfl,rfl⟩ := pairInj q v
      exact ⟨y,l,u⟩
    · rintro ⟨y,l,u⟩
      obtain ⟨p,q⟩ := pairExists H x r
      exact ⟨p,(t p).mpr ⟨k _ _ _ (ty _ _ l).1 ((m _).mpr (typed iso.1 u).2) q,x,r,y,q,l,u⟩,q⟩
  refine ⟨U,⟨?_,?_⟩,enc⟩
  · intro p hp
    obtain ⟨_,x,r,_,q,l,u⟩ := (t p).mp hp
    exact ⟨x,r,(ty _ _ l).1,(base _).mp (typed iso.1 u).2,q⟩
  · intro x hx
    obtain ⟨y,l⟩ := full.2 x hx
    obtain ⟨r,u⟩ := total iso.1 (ty _ _ l).2
    exact ⟨r,(enc _ _).mpr ⟨y,l,u⟩⟩

theorem decodeChoice (H : ZF V) {w X D J z o C c f T S U : V}
    (grid : Grid w J z o) (iso : Iso C z c f) (sh : Shows w J z o f T)
    (enc : Encodes S f U) (sel : BitChoice w X D U) : Selects w X D C c T S := by
  obtain ⟨A,s,core,gs,u,cont⟩ := sel
  let test := fun x y => ∃ r, val s x r ∧ val f y r
  obtain ⟨p,gp,m⟩ := makeGraph (A := el A) (B := row C c) H ⟨A,fun _ => Iff.rfl⟩ test
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (valF 5 1 0)))))
    (push s fun _ => f) (by intros; simp only [test,exS,andS,pairS,valS,push])
    (fun _ _ _ ⟨_,_,v⟩ => (typed iso.1 v).1) (by
      intro x hx
      obtain ⟨r,xr⟩ := total gs hx
      obtain ⟨y,_,yr⟩ := (enc x r).mp (u x r xr)
      exact ⟨y,fun t => ⟨fun ⟨v,xv,tv⟩ => iso.2.1 t y r ((unique gs xv xr) ▸ tv) yr,
        fun q => ⟨r,xr,q.symm ▸ yr⟩⟩⟩)
  refine ⟨A,p,core,gp,?_,?_⟩
  · intro x y j xy jw l
    obtain ⟨_,r,xr,yr⟩ := (m _ _).mp xy
    obtain ⟨n,b,a⟩ := grid.unpair jw
    obtain ⟨k,kw,kx,step⟩ := cont x r n b xr ((readBit grid iso a yr).mp ((sh _ _ jw).mp l))
    refine ⟨k,kw,kx,?_⟩
    intro v t vt kv
    obtain ⟨_,q,vq,tq⟩ := (m _ _).mp vt
    exact (sh _ _ jw).mpr ((readBit grid iso a tq).mpr (step v q vq kv))
  · intro x y xy
    obtain ⟨_,r,xr,yr⟩ := (m _ _).mp xy
    obtain ⟨t,xt,tr'⟩ := (enc x r).mp (u x r xr)
    exact (iso.2.1 t y r tr' yr) ▸ xt
end IU4101.Charts
