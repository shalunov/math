import IU13BWRealize

/-! Restrict an actual ground bisimulation certificate by Separation.
Transitivity keeps the matching children in the same two coordinates. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (C : Presentation P) {X T θ H β p x y : M.obj}

theorem bounded_certificate (tx : M.isTrans X) (v : P.valid p)
    (mx : M.mem x X) (my : M.mem y X) (u : Bisim M C.edges p x y) :
    ∃ T, Certificate P T ∧ M.atPair T p (M.ordered x y) ∧
      ∀ z, M.mem z T → ∃ r a b, M.mem r C.carrier ∧ M.mem a X ∧ M.mem b X ∧
        z = M.ordered r (M.ordered a b) := by
  obtain ⟨S,row,k⟩ := (witness_iff C).mp u
  obtain ⟨T,e⟩ := M.cut S (push C.carrier (M.env X))
    (fun s => ∃ r a b w, M.mem r (s 1) ∧ M.mem a (s 2) ∧ M.mem b (s 2) ∧
      w = M.ordered a b ∧ s 0 = M.ordered r w) (by int16410)
  change ∀ z, M.mem z T ↔ M.mem z S ∧ ∃ r a b w, M.mem r C.carrier ∧
    M.mem a X ∧ M.mem b X ∧ w = M.ordered a b ∧ z = M.ordered r w at e
  have bound (z) (hz : M.mem z T) :
      ∃ r a b, M.mem r C.carrier ∧ M.mem a X ∧ M.mem b X ∧ z = M.ordered r (M.ordered a b) := by
    obtain ⟨_,r,a,b,_,m,h,d,rfl,w⟩ := (e _).mp hz
    exact ⟨r,a,b,m,h,d,w⟩
  have keep {q a b} (m : Triples P S q a b) (a' : M.mem a X) (b' : M.mem b X) :
      Triples P T q a b :=
    ⟨m.1,(e _).mpr ⟨m.2,q,a,b,_,(C.valid q).mpr m.1,a',b',rfl,rfl⟩⟩
  refine ⟨T,?_,(keep (q := p) (a := x) (b := y) ⟨v,row⟩ mx my).2,bound⟩
  intro q a b t
  have h := k q a b ⟨t.1,((e _).mp t.2).1⟩
  obtain ⟨q',a',b',_,ma,mb,d⟩ := bound _ t.2
  obtain ⟨_,f⟩ := ordered_inj (M := M) d
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) f
  have step {g j} (m : M.mem g X) (n : M.mem j X)
      (l : Forward P (Triples P S) q g j) : Forward P (Triples P T) q g j := by
    intro r z le en
    obtain ⟨s,w,r',w',d'⟩ := l _ _ le en
    exact ⟨s,w,r',w',keep d' (trans_child tx m en) (trans_child tx n w')⟩
  exact ⟨step ma mb h.1,step mb ma h.2⟩

end IU13B1.SmallNames
