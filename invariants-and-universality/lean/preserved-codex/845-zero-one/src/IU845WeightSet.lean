import IU845Weight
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

theorem weightSet845 (C m : V) : ∃ W, ∀ F n, fn F (members C) (cut z w) →
    (G W F n ↔ weighted845 z w C m F n) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨D,d⟩ := h.functionsNamed (X := members C) (.ofSet C) h.namedCuts
  obtain ⟨L,l⟩ := h.namedLaws C
  obtain ⟨B,b⟩ := h.product D L
  obtain ⟨W,a⟩ := h.sep B
    (fun t => ∀ F n, op F n t → up845 z w m F n ∧ down845 z w m F n) (by fm)
  refine ⟨W,?_⟩
  intro F n ff
  constructor
  · rintro ⟨p,pw,o⟩
    obtain ⟨pb,po⟩ := (a p).mp pw
    obtain ⟨u,v,_,vl,op'⟩ := (b p).mp pb
    rw [(opUnique op' o).2] at vl
    exact ⟨(l _).mp vl,po F n o⟩
  intro wn
  obtain ⟨p,op⟩ := h.opExists F n
  refine ⟨p,(a p).mpr ⟨(b _).mpr ⟨F,n,(d F).mpr ff,(l n).mpr wn.1,op⟩,?_⟩,op⟩
  intro u v ov
  rw [(opUnique ov op).1,(opUnique ov op).2]
  exact wn.2

end ZF
end
end IU842
