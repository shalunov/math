import IU1077BankTermination
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable {D} {i j k l : D.Occ} {w v : List (Hue × D.Occ)}

/-- With a free initial point even the coloured history of a reached
raw neighbour is unique. Peel the final two edges in reverse. -/
theorem Chain.history (p : D.Chain i w j) (hi : D.FreeOcc i)
    (q : D.Chain i v j) : w = v := by
  induction p generalizing v with
  | first d =>
    cases q with
    | first => rfl
    | append _ e t => exact (hi.no_incoming d _ ⟨_,e,t⟩).elim
  | @append w j k l p e d ih =>
    cases q with
    | first t => exact (hi.no_incoming t j ⟨_,e,d⟩).elim
    | @append v j' k' _ q e' d' =>
      have ek := d.symm.unique d'.symm
      subst k'
      have ej := e.symm.unique e'.symm
      subst j'
      rw [ih q]

/-- Every visited destination is reached after a raw edge, or is the
bank neighbour of a strictly earlier raw destination. -/
theorem Chain.visits (p : D.Chain i w j) {s : D.Occ} (hs : s ∈ w.map Prod.snd) :
    (∃ v, D.Chain i v s ∧ v.length ≤ w.length) ∨
    (∃ v u, D.Chain i v u ∧ D.BankStep u s ∧ v.length < w.length) := by
  induction p with
  | @first j d =>
    simp only [List.map_singleton,List.mem_singleton] at hs
    subst s
    exact .inl ⟨_,.first d,le_rfl⟩
  | @append w j k l p e d ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with hs|rfl|rfl
    · have lt : w.length < (w ++ [(Hue.bank,k),(Hue.raw,l)]).length := by simp
      rcases ih hs with ⟨v,q,h⟩|⟨v,u,q,b,h⟩
      · exact .inl ⟨v,q,h.trans lt.le⟩
      exact .inr ⟨v,u,q,b,h.trans lt⟩
    · exact .inr ⟨w,j,p,e,by simp⟩
    exact .inl ⟨_,p.append e d,le_rfl⟩

theorem Chain.same_side (p : D.Chain i w j) (q : D.Chain i v k) : ¬ D.BankStep j k := by
  intro e
  have he : D.reading j = D.reading k := p.reverses.trans q.reverses.symm
  exact D.reverse_ne _ (e.reverses.symm.trans he.symm)

theorem Chain.start_fresh (p : D.Chain i w j) (hi : D.FreeOcc i) :
    i ∉ w.map Prod.snd := by
  intro hm
  rcases p.visits hm with ⟨_,q,_⟩|⟨_,_,_,e,_⟩
  · exact q.ne rfl
  exact hi _ e.symm

theorem Chain.bank_fresh (p : D.Chain i w j) (hi : D.FreeOcc i) (e : D.BankStep j k) :
    k ∉ w.map Prod.snd := by
  intro hk
  rcases p.visits hk with ⟨_,q,_⟩|⟨v,u,q,b,hlt⟩
  · exact p.same_side q e
  have hu := b.symm.unique e.symm
  subst u
  exact hlt.ne (congrArg List.length (q.history hi p))

theorem Chain.raw_fresh (p : D.Chain i w j) (hi : D.FreeOcc i)
    (e : D.BankStep j k) (d : D.RawStep k l) : l ∉ w.map Prod.snd := by
  intro hl
  have r := p.append e d
  rcases p.visits hl with ⟨v,q,h⟩|⟨_,_,q,b,_⟩
  · have he := congrArg List.length (q.history hi r)
    simp only [List.length_append,List.length_cons,List.length_nil] at he
    omega
  exact q.same_side r b

theorem Chain.distinct (p : D.Chain i w j) (hi : D.FreeOcc i) :
    (i :: w.map Prod.snd).Nodup := by
  refine List.nodup_cons.mpr ⟨p.start_fresh hi,?_⟩
  induction p with
  | first => simp
  | @append w j k l p e d ih =>
    rw [List.map_append,List.nodup_append]
    refine ⟨ih,by simp [d.ne],?_⟩
    intro s hs t ht eq
    subst s
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact p.bank_fresh hi e hs
    exact p.raw_fresh hi e d hs

theorem Chain.bound (p : D.Chain i w j) (hi : D.FreeOcc i) :
    w.length < D.ports.length := by
  have h := (p.distinct hi).length_le_card
  simp only [List.length_cons,List.length_map,Occ,Fintype.card_fin] at h
  omega

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
