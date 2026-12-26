import IU841FiniteBound
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)


theorem functionIntegral (h : d.Inputs K) {X : M} (l : d.law (allY X) L)
    {R : M → M → Prop} (fr : fn (el X) d.num f)
    (eval : ∀ x y, E x X → (ap f x y ↔ R x y)) :
    ∃ v, d.integral X L R v := by
  obtain ⟨a,⟨na,xa⟩,_⟩ := l.1.2 X (subRefl X)
  obtain ⟨b,fb⟩ := realize h na
  obtain ⟨i,_,hi⟩ := floorExists h b 0
  obtain ⟨u,mu,_⟩ := matchBack h (grid h 0 i.next).ok
  have du : Form.Formula1 (fun r => ∃ n, d.N n ∧ d.lower X L f n r) := by
    -- The location argument in lower is its only dependence on the integration space.
    intro α z hz
    exact Form.lowerImageDef {d with C := X} L (Form.param f) hz
  have ab : matchCut d a b.val := (matchIff h).mpr ⟨na,b.ok,fb⟩
  obtain ⟨v,sv⟩ := supExists h (fun r => ∃ n, d.N n ∧ d.lower X L f n r) du u ((matchIff h).mp mu).choose (by
    rintro r ⟨n,nn,lo⟩
    exact ⟨lo.1,lowerFinite h l i.next a xa b ab hi.le nn lo mu⟩)
  exact ⟨v,f,fr,eval,sv⟩

theorem integrateSections (h : d.Inputs K) {X Y A : M}
    (l : d.law (allY X) L) (la : d.law (allY Y) A)
    (R : M → M → Prop) (defR : Binary R) (typed : ∀ x y, R x y → E y Y) :
    ∃ v, d.integral X L (fun x => read A (R x)) v := by
  have set (x : M) : ∃ a, spec a (R x) := by
    have hd : (Set.univ : Set M).Definable₁ Language.graph {y | R x y} :=
      defR (Form.param x) (Form.varAt (0 : Fin 1))
    obtain ⟨a,ea⟩ := h.zf.separation _ hd Y
    exact ⟨a,fun y => (ea y).trans ⟨And.right,fun t => ⟨typed x y t,t⟩⟩⟩
  have dq : Binary (fun x v => read A (R x) v) := by
    intro α x v hx hv
    apply Form.ex
    refine Form.both ?_ (Form.apDef (Form.param _) (Form.varAt _) (Form.liftV hv))
    apply Form.all
    exact Form.equiv (Form.mem (Form.varAt _) (Form.varAt _))
      (defR (Form.liftV (Form.liftV hx)) (Form.varAt _))
  obtain ⟨u,fu,eu⟩ := collect h.zf X d.num (fun x v => read A (R x) v) dq (by
    intro x _
    obtain ⟨a,ea⟩ := set x
    have ay : sub a Y := fun y ya => typed x y ((ea _).mp ya)
    obtain ⟨v,⟨_,av⟩,_⟩ := la.1.2 a ay
    refine ⟨v,⟨a,ea,av⟩,?_⟩
    rintro w ⟨b,eb,bw⟩
    obtain rfl := h.zf.unique eb ea
    exact apUnique la.1 bw av) (fun _ _ _ q => (apTyped la.1.1 q.choose_spec.2).2)
  exact functionIntegral h l fu fun x v xx => (eu x v).trans (and_iff_right xx)

theorem rows (h : d.Inputs K) (hl : d.fair L) (A : M) (la : d.finite A) (B : M)
    (eb : d.event B) : ∃ u, d.row L A B u := by
  exact integrateSections h hl.1.1 la (ap B) (fun x y => Form.apDef (Form.param _) x y)
    (fun _ _ xy => (apTyped eb xy).2)

theorem cols (h : d.Inputs K) (hl : d.fair L) (A : M) (la : d.finite A) (B : M)
    (eb : d.event B) : ∃ u, d.col L A B u := by
  exact integrateSections h la hl.1.1 (fun y x => ap B x y) (fun y x => Form.apDef (Form.param _) x y)
    (fun _ _ xy => (apTyped eb xy).1)
end
end IU841.Link
