import ProductLiterals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {a X Y D : ZFSet.{u}} (v : StepBound M omega a)
    (h : IsCohen M X a P) (w : IsCohen M Y omega Q)

def AntichainIn (R : InternalForcing M) (D : ZFSet.{u}) :=
  D ⊆ R.carrier ∧ ∀ r s : R.Conditions, r.val ∈ D → s.val ∈ D →
    ∀ z : R.Conditions, R.le z r → R.le z s → r = s

include B J v h w in
theorem signed_conflict (m : X ∪ Y ∈ M) (r s : R.Conditions)
    (apart : ∀ u : R.Conditions, R.le u r → R.le u s → False) :
    ∃ z ∈ Cells (X ∪ Y), Literal M one r.val z ∧ Literal M ∅ s.val z := by
  obtain ⟨p,q,rfl⟩ := J.unpack r
  obtain ⟨p',q',rfl⟩ := J.unpack s
  have key : ∃ i ∈ digits, ∃ x ∈ X ∪ Y, ∃ d ∈ digits, ∃ e ∈ digits,
      Mark p.val q.val i x d ∧ Mark p'.val q'.val i x e ∧ d ≠ e := by
    rcases product_clash B J v h w p p' q q' apart with k|k
    · obtain ⟨x,d,e,t,u,a,b,n⟩ := k
      obtain ⟨_,sub,f⟩ := h.typed p
      exact ⟨_,zero_digit,x,mem_union.mpr (.inl (sub (pair_mem_prod.mp (f.1 a)).1)),
        d,t,e,u,.inl ⟨rfl,a⟩,.inl ⟨rfl,b⟩,n⟩
    obtain ⟨x,d,e,t,u,a,b,n⟩ := k
    obtain ⟨_,sub,f⟩ := w.typed q
    exact ⟨_,one_digit,x,mem_union.mpr (.inr (sub (pair_mem_prod.mp (f.1 a)).1)),
      d,t,e,u,.inr ⟨rfl,a⟩,.inr ⟨rfl,b⟩,n⟩
  obtain ⟨i,a,x,t,d,b,e,c,k,l,n⟩ := key
  have xm := B.transitive m t
  exact ⟨atom i x e,pair_mem_prod.mpr ⟨a,pair_mem_prod.mpr ⟨t,c⟩⟩,
    literal_put B J p q a xm c b k (.inr ⟨rfl,n⟩),
    literal_put B J p' q' a xm c c l (.inl ⟨rfl,rfl⟩)⟩

include B J v h w in
theorem product_chain (rx : Ranked M X) (ry : Ranked M Y) (rd : Ranked M D)
    (k : AntichainIn R D) : Below M D a := by
  have t := Ranked.sum B rx ry
  have z := Ranked.cells B t
  have ra := (v.square B).rank v.mem (B.idBound v.mem)
  have lm := literal_mem B rd.1 t.1 (B.transitive B.bits zero_digit)
  have nm := literal_mem B rd.1 t.1 (B.transitive B.bits one_digit)
  have l := literal_small B J v h w k.1 ∅
  have n := literal_small B J v h w k.1 one
  refine Conflicting.bound B v ⟨z.1,rd,lm,nm,l,n,?_,?_⟩ (Ranked.mul B z ra)
  · intro r e x j u b
    obtain ⟨p,q,g⟩ := J.unpack ⟨r,k.1 e⟩
    have eq : r = pair p.val q.val := congrArg Subtype.val g
    obtain ⟨i,_,a,y,rfl⟩ := mem_prod.mp j
    obtain ⟨x,_,d,_,rfl⟩ := mem_prod.mp y
    have i' := (rel_mem.mp u).2.2
    have j' := (rel_mem.mp b).2.2
    rw [eq] at i' j'
    obtain ⟨_,_,c,f⟩ := literal_read i'
    obtain ⟨_,_,c',f'⟩ := literal_read j'
    obtain ⟨_,_,y⟩ := h.typed p
    obtain ⟨_,_,y'⟩ := w.typed q
    have l₁ := (f.resolve_right (fun t => zero_ne_one t.1)).2
    have l₂ := (f'.resolve_left (fun t => zero_ne_one t.1.symm)).2
    exact l₂ ((mark_single y y' c' c).trans l₁)
  intro r e s m ne
  obtain ⟨x,j,q,l⟩ := signed_conflict B J v h w t.1 ⟨r,k.1 e⟩ ⟨s,k.1 m⟩
    (fun z i j => ne (congrArg Subtype.val (k.2 _ _ e m z i j)))
  exact ⟨x,j,rel_mem.mpr ⟨e,j,q⟩,rel_mem.mpr ⟨m,j,l⟩⟩

end IU1634.Internal
