import IU882CoinCore
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

variable {U Z : N M → Prop} {f : Fn M}

/-- Count all incidences in large fibres. Induction and cardinality are internal. -/
theorem fibre_count (p : LocalPred M U) (q : LocalPred M Z) (u : Card U m) (v : Card Z k)
    (t : Inside f) (h : ∀ i, U i → pow n ≤ stretch (count (fun w => Z w ∧ f w = i)) j) :
    stretch m n ≤ stretch k j := by
  let L := fun i w => U w ∧ w < i
  let R := fun i w => Z w ∧ f w < i
  let S₀ := fun i w => Z w ∧ f w = i
  have l : SeqDef M L := fun a b => (p b).and (b.lt a)
  have r : SeqDef M R := fun a b => (q b).and (((FnV.fixed t).call b).lt a)
  have s : SeqDef M S₀ := fun a b => (q b).and (((FnV.fixed t).call b).eq a)
  obtain ⟨b,g⟩ := u.bounded
  obtain ⟨c,e⟩ := v.bounded
  have left (i) : Card (L i) (count (L i)) :=
    counted (l.row i) ⟨b,fun _ w => g _ w.1⟩
  have right (i) : Card (R i) (count (R i)) :=
    counted (r.row i) ⟨c,fun _ w => e _ w.1⟩
  have single (i) : Card (S₀ i) (count (S₀ i)) :=
    counted (s.row i) ⟨c,fun _ w => e _ w.1⟩
  have bound (i) : stretch (count (L i)) n ≤ stretch (count (R i)) j := by
    apply D.ind (r:=fun i => stretch (count (L i)) n ≤ stretch (count (R i)) j) _ _ _ i
    · let a := Num.norm (V.root M)
      exact (stretchD (l.size a) (Num.const _)).le (stretchD (r.size a) (Num.const _))
    · rw [(Card.zero (P:=L 0) (fun _ x => lt0 _ x.2)).value,zero_stretch]
      exact zle _
    · intro a ih
      have b₁ : count (R (S a)) = plus (count (R a)) (count (S₀ a)) := by
        apply Card.value
        apply (right a).add (single a)
        · exact fun _ x y => ir _ (y.2 ▸ x.2 : a < a)
        intro w; unfold R S₀; rw [ltS]
        exact ⟨fun ⟨z,o⟩ => o.elim (fun b => .inr ⟨z,b⟩) (fun b => .inl ⟨z,b⟩),
          fun o => o.elim (fun b => ⟨b.1,.inr b.2⟩) (fun b => ⟨b.1,.inl b.2⟩)⟩
      rw [b₁,stretch_add]
      by_cases d : U a
      · have b₂ : count (L (S a)) = S (count (L a)) := by
          apply Card.value
          apply (left a).insert (x:=a) (fun z => ir _ z.2)
          intro w; unfold L; rw [ltS]
          exact ⟨fun ⟨z,o⟩ => o.elim Or.inr (fun v => .inl ⟨z,v⟩),
            by rintro (⟨x,y⟩|rfl); exact ⟨x,.inr y⟩; exact ⟨d,refl _⟩⟩
        rw [b₂,show S (count (L a)) = plus (count (L a)) 1 from by
          rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add]
        exact sum_mono ih (h _ d)
      · have b₂ : count (L (S a)) ≤ count (L a) :=
          (left _).subset (left _) fun _ x =>
            ⟨x.1,(ltS.mp x.2).resolve_left fun r => d (r ▸ x.1)⟩
        exact ll (stretch_mono _ b₂) (ll ih (leP _ _))
  exact ll (stretch_mono _ (u.subset (left b) fun _ a => ⟨a,g _ a⟩))
    (ll (bound b) (stretch_mono _ ((right b).subset v fun _ a => a.1)))

end IU882.Coin
