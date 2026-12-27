import IU1077RouteVertices
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable (s : D.Survivor)

/-- The only possible repetition in the whole vertex sequence is
the initial and terminal center of the same signed face. -/
theorem ordered_vertex_eq {m n : ℕ} (hm : m < n) (hn : n ≤ (D.routeOcc s).length+1) :
    D.routeAt s m = D.routeAt s n ↔
    m = 0 ∧ n = (D.routeOcc s).length+1 ∧
      D.faceLabel s.val = D.faceLabel (D.pair s.val) := by
  constructor
  · intro he
    have h₀ : m = 0 := by
      cases m with
      | zero => rfl
      | succ m =>
        have h : m < (D.routeOcc s).length := by omega
        rw [D.route_joint s m h] at he
        by_cases hl : n = (D.routeOcc s).length+1
        · rw [hl,D.route_last_vertex] at he
          contradiction
        cases n with
        | zero => omega
        | succ n =>
          have k : n < (D.routeOcc s).length := by omega
          rw [D.route_joint s n k] at he
          have eq : (⟨m,h⟩ : Fin (D.routeOcc s).length) = ⟨n,k⟩ :=
            (D.route_spec s).2.2.1.get_inj_iff.mp (Sum.inl.inj he)
          have : m = n := congrArg Fin.val eq
          omega
    subst m
    rw [D.route_first_vertex] at he
    have h₁ : n = (D.routeOcc s).length + 1 := by
      by_contra h
      cases n with
      | zero => omega
      | succ n =>
        rw [D.route_joint s n (by omega)] at he
        contradiction
    rw [h₁,D.route_last_vertex] at he
    exact ⟨rfl,h₁,Sum.inr.inj he⟩
  rintro ⟨rfl,rfl,h⟩
  rw [D.route_first_vertex,D.route_last_vertex,h]

theorem consecutive_joint {i j : D.RouteIndex s} (e : i.val+1 = j.val) :
    D.routeAt s j.val = .inl ((D.routeOcc s)[i.val]'(by have := j.isLt; omega)) ∧
    (D.passEnds (D.routePass s i)).2 = (D.passEnds (D.routePass s j)).1 := by
  have hj := j.isLt
  rw [D.route_pass_ends,D.route_pass_ends]
  exact ⟨(congrArg (D.routeAt s) e.symm).trans (D.route_joint s i.val (by omega)),
    congrArg (D.routeAt s) e⟩

/-- Ordered positions make the forward joint and the optional closing
center two separate cases. This statement still concerns vertex names. -/
theorem shared_endpoints (i j : D.RouteIndex s) (h : i < j) (v : D.PageVertex) :
    D.pageIncident (D.routePiece s i) v ∧ D.pageIncident (D.routePiece s j) v ↔
    (i.val+1 = j.val ∧ v = D.routeAt s j.val) ∨
    (i.val = 0 ∧ j.val = (D.routeOcc s).length ∧
      D.faceLabel s.val = D.faceLabel (D.pair s.val) ∧ v = .inr (D.faceLabel s.val)) := by
  rw [D.route_incident,D.route_incident]
  have hi : i.val < j.val := h
  have hj := j.isLt
  constructor
  · rintro ⟨a|a,b|b⟩
    · have k := (D.ordered_vertex_eq s hi hj.le).mp (a.symm.trans b)
      omega
    · obtain ⟨h₀,h₁,he⟩ :=
        (D.ordered_vertex_eq s (Nat.lt_succ_of_lt hi) hj).mp (a.symm.trans b)
      exact .inr ⟨h₀,Nat.succ.inj h₁,he,by rw [a,h₀,D.route_first_vertex]⟩
    · by_cases e : i.val+1 = j.val
      · exact .inl ⟨e,b⟩
      have k := (D.ordered_vertex_eq s (show i.val+1 < j.val by omega) hj.le).mp
        (a.symm.trans b)
      omega
    have k := (D.ordered_vertex_eq s (Nat.succ_lt_succ hi) hj).mp (a.symm.trans b)
    omega
  rintro (⟨e,b⟩|⟨h₀,h₁,he,a⟩)
  · exact ⟨.inr (by rw [e,b]),.inl b⟩
  exact ⟨.inl (by rw [a,h₀,D.route_first_vertex]),
    .inr (by rw [a,h₁,D.route_last_vertex,he])⟩

theorem ordered_piece_ne (i j : D.RouteIndex s) (h : i < j) :
    D.routePiece s i ≠ D.routePiece s j := by
  intro he
  have common (v : D.PageVertex) (hv : D.pageIncident (D.routePiece s i) v) :=
    (D.shared_endpoints s i j h v).mp ⟨hv,he ▸ hv⟩
  have first := common _ (Or.inl rfl : D.pageIncident (D.routePiece s i)
      (D.pageEnds (D.routePiece s i)).1)
  have second := common _ (Or.inr rfl : D.pageIncident (D.routePiece s i)
      (D.pageEnds (D.routePiece s i)).2)
  have hn := (D.route_bounds s).1
  have ne := D.pageEnds_ne (D.routePiece s i)
  rcases first with ⟨ha,a⟩|⟨ha,ha',_,a⟩ <;> rcases second with ⟨hb,b⟩|⟨hb,hb',_,b⟩
  · exact ne (a.trans b.symm)
  · omega
  · omega
  exact ne (a.trans b.symm)

theorem route_piece_injective : Function.Injective (D.routePiece s) := by
  intro i j h
  rcases lt_trichotomy i j with lt|e|lt
  · exact (D.ordered_piece_ne s i j lt h).elim
  · exact e
  exact (D.ordered_piece_ne s j i lt h.symm).elim

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
