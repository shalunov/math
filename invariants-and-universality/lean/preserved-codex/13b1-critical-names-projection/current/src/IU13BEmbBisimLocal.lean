import IU13BEmbLabels
import IU11121Bisim

/-! The certificate of a bisimulation is a specific set of rows. Its
step test can be bounded to any transitive set containing both the
order edges and the row set. -/
namespace IU13B1.Large.Emb.BisimTest
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row)
variable {M : ZFCModel.{0}} {X R T p a b : M.obj}

def ReadIn (M : ZFCModel.{0}) (X R p a x : M.obj) :=
  ∃ t, M.mem t X ∧ Link M X R p t ∧ Link M X x a t

def RowIn (M : ZFCModel.{0}) (X T p a b : M.obj) :=
  ∃ z, M.mem z X ∧ Link M X T p z ∧
    ∃ u, M.mem u X ∧ ∃ v, M.mem v X ∧
      IsPair M X a a u ∧ IsPair M X a b v ∧ IsPair M X u v z

def StepIn (M : ZFCModel.{0}) (X R T p a b : M.obj) :=
  ∀ q, M.mem q X → ∀ x, M.mem x X → Link M X R q p → ReadIn M X R q x a →
    ∃ r, M.mem r X ∧ ∃ y, M.mem y X ∧
      Link M X R r q ∧ ReadIn M X R r y b ∧ RowIn M X T r x y

def CertIn (M : ZFCModel.{0}) (X R T : M.obj) :=
  ∀ p, M.mem p X → ∀ a, M.mem a X → ∀ b, M.mem b X →
    Link M X R p p → RowIn M X T p a b →
    StepIn M X R T p a b ∧ StepIn M X R T p b a

theorem read_iff (tx : M.isTrans X) (mr : M.mem R X)
    (mp : M.mem p X) (ma : M.mem a X) (mb : M.mem b X) :
    ReadIn M X R p a b ↔ Reads M R p a b := by
  constructor
  · rintro ⟨t,mt,e,f⟩
    exact ⟨t,(link_iff tx mr mp mt).mp e,(link_iff tx mb ma mt).mp f⟩
  · rintro ⟨t,e,f⟩
    have mt := edge_mem tx mr e
    exact ⟨t,mt,(link_iff tx mr mp mt).mpr e,(link_iff tx mb ma mt).mpr f⟩

theorem name_mem (tx : M.isTrans X) (mb : M.mem b X)
    (read : Reads M R p a b) : M.mem a X := by
  obtain ⟨_,_,k⟩ := read
  exact key_mem tx mb k

theorem row_iff (tx : M.isTrans X) (mt : M.mem T X)
    (mp : M.mem p X) (ma : M.mem a X) (mb : M.mem b X) :
    RowIn M X T p a b ↔ Row M T p a b := by
  constructor
  · rintro ⟨z,mz,h,u,mu,v,mv,l,r,g⟩
    have t := (link_iff tx mt mp mz).mp h
    rw [(isPair_iff tx mu mv mz).mp g,(isPair_iff tx ma ma mu).mp l,
      (isPair_iff tx ma mb mv).mp r] at t
    exact t
  · intro h
    have mz := edge_mem tx mt h
    refine ⟨_,mz,(link_iff tx mt mp mz).mpr h,M.pair a a,
      tx _ mz _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),M.pair a b,
      tx _ mz _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),?_,?_,?_⟩ <;>
      exact fun _ _ => M.laws.pair_spec _ _ _

theorem row_mem (tx : M.isTrans X) (mt : M.mem T X) (h : Row M T p a b) :
    M.mem a X ∧ M.mem b X := by
  have mz := edge_mem tx mt h
  have pair := tx _ mz (M.pair a b) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tx _ pair _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tx _ pair _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem step_in_iff (tx : M.isTrans X) (mr : M.mem R X) (mt : M.mem T X)
    (mp : M.mem p X) (ma : M.mem a X) (mb : M.mem b X) :
    StepIn M X R T p a b ↔ Step M R T p a b := by
  constructor
  · intro h q x qp read
    have mq := key_mem tx mr qp
    have mx := name_mem tx ma read
    obtain ⟨r,mr',y,my,u,v,w⟩ := h _ mq _ mx ((link_iff tx mr mq mp).mpr qp)
      ((read_iff tx mr mq mx ma).mpr read)
    exact ⟨r,y,(link_iff tx mr mr' mq).mp u,(read_iff tx mr mr' my mb).mp v,
      (row_iff tx mt mr' mx my).mp w⟩
  · intro h q mq x mx qp read
    obtain ⟨r,y,u,v,w⟩ := h q x ((link_iff tx mr mq mp).mp qp)
      ((read_iff tx mr mq mx ma).mp read)
    have mr' := key_mem tx mr u
    have my := name_mem tx mb v
    exact ⟨r,mr',y,my,(link_iff tx mr mr' mq).mpr u,(read_iff tx mr mr' my mb).mpr v,
      (row_iff tx mt mr' mx my).mpr w⟩

theorem cert_in_iff (tx : M.isTrans X) {P : IU11121.Forcing.Order M.toSets}
    (C : Presentation P) (mr : M.mem C.edges X) (mt : M.mem T X) :
    CertIn M X C.edges T ↔ Certificate P T := by
  constructor
  · intro h p a b t
    have e := (diag C).mpr t.1
    have mp := key_mem tx mr e
    obtain ⟨ma,mb⟩ := row_mem tx mt t.2
    have f := h _ mp _ ma _ mb ((link_iff tx mr mp mp).mpr e)
      ((row_iff tx mt mp ma mb).mpr t.2)
    exact ⟨(step_iff C T).mp ((step_in_iff tx mr mt mp ma mb).mp f.1),
      (step_iff C T).mp ((step_in_iff tx mr mt mp mb ma).mp f.2)⟩
  · intro h p mp a ma b mb l r
    have f := h p a b ⟨(diag C).mp ((link_iff tx mr mp mp).mp l),
      (row_iff tx mt mp ma mb).mp r⟩
    exact ⟨(step_in_iff tx mr mt mp ma mb).mpr ((step_iff C T).mpr f.1),
      (step_in_iff tx mr mt mp mb ma).mpr ((step_iff C T).mpr f.2)⟩

end IU13B1.Large.Emb.BisimTest
