import B2InsideBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

variable {A D c E n R₀ : V.obj} {N : SharpTruthFrame V U A}

variable {L : Lexicon V}

theorem bankGiven.maps (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (f x : Nat) :
    insideDef V I p (fun s => V.Map (s f) V.omega (s x)) :=
  b.om.use (R := fun s t => V.Map (s f) t (s x)) (insideDef.isMap h _ (f+1) 0 (x+1))

theorem bankGiven.push (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (f g x : Nat) :
    insideDef V I p (fun s => sharpAssignmentPush V (s f) (s g) (s x)) := by
  have z := b.zero.use (R := fun s t => V.atPair (s g) t (s x))
    (insideDef.pair h p (g+1) 0 (x+1))
  have d : insideDef V I p (fun s => ∀ n, V.mem n V.omega → ∀ j, I j →
      ∀ y, I y → j = V.succ n → V.atPair (s f) n y → V.atPair (s g) j y) := by
    repeat first | apply givenField.all b.om h | apply insideDef.forall | apply insideDef.imp | apply insideDef.succ h | apply insideDef.pair h
  refine (z.both d).congr ?_
  intro s m
  constructor
  · rintro ⟨a,t⟩
    refine ⟨a,?_⟩
    rintro i _ y u rfl e
    exact t i u _ (h.actual_omega.2.2 _ u).2.1 _ (h.right (m _) e) rfl e
  exact fun v => ⟨v.1,fun i u j _ y _ => v.2 i j y u⟩

theorem bankGiven.atomic (h : SharpActualInnerZF V I) (b : bankGiven V I p L A) (c g : Nat) :
    insideDef V I p (fun s =>
      sharpAtomic V L.el L.er L.ml L.mr L.markTag A (s c) (s g)) := by
  have d : insideDef V I p (fun s =>
      (∃ i, I i ∧ ∃ j, I j ∧ ∃ x, I x ∧ V.atPair L.el (s c) i ∧ V.atPair L.er (s c) j ∧
        V.atPair (s g) i x ∧ V.atPair (s g) j x) ∨
      (∃ i, I i ∧ ∃ j, I j ∧ ∃ x, I x ∧ ∃ y, I y ∧ V.atPair L.ml (s c) i ∧ V.atPair L.mr (s c) j ∧
        V.atPair (s g) i x ∧ V.atPair (s g) j y ∧ V.mem x y) ∨
      (∃ i, I i ∧ ∃ x, I x ∧ V.atPair L.markTag (s c) i ∧ V.atPair (s g) i x ∧ V.mem x A)) := by
    repeat first | apply insideDef.either | apply insideDef.exists | apply insideDef.both | apply givenField.edge h b.el | apply givenField.edge h b.er | apply givenField.edge h b.ml | apply givenField.edge h b.mr | apply givenField.edge h b.marker | apply givenField.mem b.par | apply insideDef.pair h | apply insideDef.mem
  refine d.congr ?_
  intro s m
  constructor
  · rintro (⟨i,_,j,_,x,_,t⟩|⟨i,_,j,_,x,_,y,_,t⟩|⟨i,_,x,_,t⟩)
    · exact .inl ⟨i,j,x,t⟩
    · exact .inr (.inl ⟨i,j,x,y,t⟩)
    exact .inr (.inr ⟨i,x,t⟩)
  rintro (⟨i,j,x,e,r,u,v⟩|⟨i,j,x,y,e,r,u,v,t⟩|⟨i,x,e,u,t⟩)
  · exact .inl ⟨i,h.right b.el.1 e,j,h.right b.er.1 r,x,h.right (m _) u,e,r,u,v⟩
  · exact .inr (.inl ⟨i,h.right b.ml.1 e,j,h.right b.mr.1 r,x,h.right (m _) u,y,h.right (m _) v,e,r,u,v,t⟩)
  exact .inr (.inr ⟨i,h.right b.marker.1 e,x,h.right (m _) u,e,u,t⟩)

end IU13B2.Dyadic.InternalTree.Loom
