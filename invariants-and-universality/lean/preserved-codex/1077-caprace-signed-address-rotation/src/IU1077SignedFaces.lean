import IU1077RotationWalk
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Labels for the signed cycles, one per indexed triangle and an
exterior label precisely when the perimeter is nonempty. -/
abbrev SignedFace := D.Face ⊕ PLift (0 < D.perimeter.length)

def faceLabel : D.Address → D.SignedFace
  | .inl (u,_) => .inl u
  | .inr k => .inr ⟨Nat.zero_lt_of_lt k.isLt⟩

def faceStart : D.SignedFace → D.Address
  | .inl u => .inl (u,0)
  | .inr ⟨hn⟩ => D.onExterior ⟨0,hn⟩

theorem faceLabel_start (t : D.SignedFace) : D.faceLabel (D.faceStart t) = t := by
  rcases t with u | ⟨hn⟩ <;> rfl

theorem faceLabel_exact (a b : D.Address) :
    D.sigma.SameCycle a b ↔ D.faceLabel a = D.faceLabel b := by
  rcases a with ⟨u,j⟩ | k
  · rw [D.triangle_class]
    rcases b with ⟨v,i⟩ | l
    · simp only [Sum.inl.injEq,Prod.mk.injEq,faceLabel]
      constructor
      · rintro ⟨m,h,_⟩
        exact h.symm
      intro e
      exact ⟨i,e.symm,rfl⟩
    simp [faceLabel]
  rw [D.exterior_class]
  rcases b with ⟨v,i⟩ | l
  · simp [faceLabel]
  exact ⟨fun _ => rfl,fun _ => ⟨l,rfl⟩⟩

abbrev SigmaOrbit := Quotient (Equiv.Perm.SameCycle.setoid D.sigma)

def sigmaClass (a : D.Address) : D.SigmaOrbit := Quotient.mk _ a

def signedEquiv : D.SigmaOrbit ≃ D.SignedFace where
  toFun := Quotient.lift D.faceLabel (fun a b h => (D.faceLabel_exact a b).mp h)
  invFun t := D.sigmaClass (D.faceStart t)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      exact (D.faceLabel_exact (D.faceStart (D.faceLabel a)) a).mpr (D.faceLabel_start _)
  right_inv := D.faceLabel_start

theorem signed_triangle (u : D.Face) (j : Fin 3) :
    D.signedEquiv (D.sigmaClass (.inl (u,j))) = .inl u := rfl

theorem signed_exterior (k : Fin D.perimeter.length) :
    D.signedEquiv (D.sigmaClass (.inr k)) = .inr ⟨Nat.zero_lt_of_lt k.isLt⟩ := rfl

theorem exterior_exists :
    (∃ q : D.SigmaOrbit, ∃ t, D.signedEquiv q = .inr t) ↔ 0 < D.perimeter.length := by
  constructor
  · rintro ⟨_,⟨hn⟩,_⟩
    exact hn
  intro hn
  exact ⟨D.sigmaClass (.inr ⟨0,hn⟩),⟨hn⟩,rfl⟩

theorem zero_perimeter (hn : D.perimeter.length = 0) :
    IsEmpty (Fin D.perimeter.length) ∧
    (∀ a : D.Address, ∃ u j, a = .inl (u,j)) ∧
    ∀ q : D.SigmaOrbit, ∃! u : D.Face, D.signedEquiv q = .inl u := by
  refine ⟨(D.empty_exterior hn).1,(D.empty_exterior hn).2,?_⟩
  intro q
  rcases h : D.signedEquiv q with u | ⟨hp⟩
  · exact ⟨u,rfl,fun _ he => Sum.inl.inj he.symm⟩
  exact (Nat.ne_of_gt hp.down hn).elim

theorem positive_perimeter (hn : 0 < D.perimeter.length) :
    ∃! q : D.SigmaOrbit, ∀ k : Fin D.perimeter.length, D.sigmaClass (.inr k) = q := by
  let first : Fin D.perimeter.length := ⟨0,hn⟩
  refine ⟨D.sigmaClass (.inr first),fun k => ?_,fun _ h => (h first).symm⟩
  exact D.signedEquiv.injective rfl

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
