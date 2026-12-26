import IU841ChangeTape

set_option pp.proofs false
set_option pp.universes true
set_option pp.maxSteps 1000000
#print IU841.Link.ratioEntry
#print IU841.Link.ratioCode
#print IU841.Link.Coordinate
#print IU841.Data.lifted
#print IU841.Data.lower
#print IU841.Data.integral
#print IU841.Data.row
#print IU841.Data.col
#print IU841.Data.AE
#print IU841.Data.Null
#print IU841.Data.raw
#print IU841.Data.event
#print IU841.Data.within
#print IU841.Data.test
#print IU841.Data.hit
#print IU841.Data.restrictOff
#print IU841.Data.shrunk
#check @IU841.Link.ratioIff
#print axioms IU841.Link.ratioIff
#check @IU841.Link.ratioSelf
#print axioms IU841.Link.ratioSelf
#check @IU841.Link.ratioAdd
#print axioms IU841.Link.ratioAdd
#check @IU841.Link.ratioLaw
#print axioms IU841.Link.ratioLaw
#check @IU841.Link.ratioSmall
#print axioms IU841.Link.ratioSmall
#check @IU841.Link.normalize
#print axioms IU841.Link.normalize
#check @IU841.Link.finiteOps
#print axioms IU841.Link.finiteOps
#check @IU841.Link.fairMass
#print axioms IU841.Link.fairMass
#check @IU841.Link.flipInvariant
#print axioms IU841.Link.flipInvariant
#check @IU841.Link.branchEqual
#print axioms IU841.Link.branchEqual
#check @IU841.Link.subInvariant
#print axioms IU841.Link.subInvariant
#check @IU841.Link.coordinateIndex
#print axioms IU841.Link.coordinateIndex
#check @IU841.Link.projectMass
#print axioms IU841.Link.projectMass
#check @IU841.Link.inverseCodes
#print axioms IU841.Link.inverseCodes
#check @IU841.Link.coordinate
#print axioms IU841.Link.coordinate
#check @IU841.Link.sameLower
#print axioms IU841.Link.sameLower
#check @IU841.Link.changeTape
#print axioms IU841.Link.changeTape

open FirstOrder IU841 IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K L : M}

-- Type integration only. Each open field is a variable in the context.
-- No new conditional whole theorem is declared or checked as an original.
section Residual
variable (h : d.Inputs K) (hl : d.fair L)
variable (part : PositivePart d L)
variable (rows : ∀ A, d.finite A → ∀ B, d.event B → ∃ u, d.row L A B u)
variable (ordered : ∀ A B a b, d.event A → d.event B →
    (∀ x y, ap A x y → ap B x y) → d.row L K A a → d.row L K B b →
    le a b ∧ (le b a → d.AE L (fun x => d.Null K (Data.diff (ap B x) (ap A x)))))
variable (sections : ∀ p r, d.evenOdd p r → ∀ W, rel (el d.C) (el d.C) W →
    d.AE L (fun x => ∃ s t, ap p x s ∧ ap r x t ∧ ap W s t) →
      ∃ t, E t d.C ∧ d.AE L (fun s => ap W s t))
variable (fubini : ∀ ρ, d.raw ρ → ∀ G, rel (el d.C) (el d.C) G →
    ∀ a b, d.row L ρ G a →
      d.integral d.C ρ (fun t => read L (fun x => ap G x t)) b → a = b)
variable (cols : ∀ A, d.finite A → ∀ B, d.event B → ∃ u, d.col L A B u)
variable (rowNull : ∀ A, d.finite A → ∀ B, d.event B → d.row L A B d.O →
    d.AE L (fun x => read A (ap B x) d.O))
variable (constant : ∀ A, d.finite A → ∀ B, d.event B → ∀ u, d.num u →
    d.AE L (fun x => read A (ap B x) u) → d.row L A B u)
variable (rowInterval : ∀ A B, d.finite A → d.prob d.Y B → below A B →
    ∀ s t, ap A d.Y s → d.plus s t d.I → ∀ G, d.event G →
    ∀ a b, d.row L A G a → d.row L B G b → d.within a b t)
variable (colInterval : ∀ A B, d.finite A → d.prob d.Y B → below A B →
    ∀ s t, ap A d.Y s → d.plus s t d.I → ∀ G, d.event G →
    ∀ a b, d.col L A G a → d.col L B G b → d.within a b t)

set_option pp.proofs true
#check Data.remaining h hl
  ⟨ideals h hl K h.prior.1,rows K h.prior.1,ordered,changeTape h hl,sections⟩
  (chooseCodes h.zf h.ad L) (epsilons h) (unitBound h hl) (budgets h hl) (split h)
  (coordinate h hl)
  ⟨ideals h hl,verticalNull h hl,countableNull h hl,colZero h hl,rowNull,constant,rows,cols,
    rowInterval,colInterval⟩
  ⟨completion h,fubini⟩ (finiteOps h) (regularity h) (numeric h) (addition h)
  ⟨comparison h,part⟩
end Residual

