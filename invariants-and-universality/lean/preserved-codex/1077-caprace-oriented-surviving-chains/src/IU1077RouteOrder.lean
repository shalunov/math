import IU1077RoutePass
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable {D} {i j : D.Occ} {w : List (Hue × D.Occ)}

theorem Follows.letter (p : D.Follows i w j) (k : ℕ) (hk : k < w.length) :
    D.Stroke w[k].1 ((i :: w.map Prod.snd)[k]'(by simp; omega)) w[k].2 := by
  induction w generalizing i k with
  | nil => exact (Nat.not_lt_zero k hk).elim
  | cons e w ih =>
    obtain ⟨c,z⟩ := e
    cases k with
    | zero => exact p.1
    | succ k => exact ih p.2 k (Nat.lt_of_succ_lt_succ hk)

theorem Follows.last_occ (p : D.Follows i w j) :
    (i :: w.map Prod.snd)[w.length]'(by simp) = j := by
  induction w generalizing i with
  | nil => exact p
  | cons e w ih =>
    obtain ⟨c,z⟩ := e
    exact ih p.2

variable (D) (s : D.Survivor)

/-- The N occurrences give N+1 ordered pieces, including two spokes. -/
abbrev RouteIndex := Fin ((D.routeOcc s).length + 1)

def routeAt : ℕ → D.PageVertex
  | 0 => .inr (D.faceLabel s.val)
  | k+1 => if h : k < (D.routeOcc s).length then .inl (D.routeOcc s)[k]
      else .inr (D.faceLabel (D.pair s.val))

theorem route_first_vertex : D.routeAt s 0 = .inr (D.faceLabel s.val) := rfl

theorem route_joint (k : ℕ) (hk : k < (D.routeOcc s).length) :
    D.routeAt s (k+1) = .inl (D.routeOcc s)[k] := by
  rw [routeAt,dite_eq_left hk]

theorem route_last_vertex : D.routeAt s ((D.routeOcc s).length+1) =
    .inr (D.faceLabel (D.pair s.val)) := by
  rw [routeAt,dite_eq_right (lt_irrefl _)]

theorem route_first_site : D.routeAt s 1 = .inl (D.site s.val) := by
  exact D.route_joint s 0 (by have := (D.route_bounds s).1; omega)

theorem route_last_site : D.routeAt s (D.routeOcc s).length = .inl (D.site (D.pair s.val)) := by
  rw [D.route_length,D.route_joint s _ (by rw [D.route_length]; omega)]
  exact congrArg Sum.inl (D.route_spec s).1.last_occ

def routeLetter (k : ℕ) (hk : k < (D.routeWord s).length) : D.Pass :=
  D.strokePass ((D.route_spec s).1.letter k hk)

theorem route_letter_ends (k : ℕ) (hk : k < (D.routeWord s).length) :
    D.passEnds (D.routeLetter s k hk) = (D.routeAt s (k+1),D.routeAt s (k+2)) := by
  have hl := D.route_length s
  rw [routeLetter,D.stroke_ends,D.route_joint s k (by omega),D.route_joint s (k+1) (by omega)]
  simp only [routeOcc,List.getElem_cons_succ,List.getElem_map]

/-- At indices 1 through the word length keep the corresponding letter
in its original order. The last spoke traverses site to center. -/
def routePass (k : D.RouteIndex s) : D.Pass :=
  match k.val with
  | 0 => (.inr (.inr s.val),true)
  | n+1 => if h : n < (D.routeWord s).length then D.routeLetter s n h
      else (.inr (.inr (D.pair s.val)),false)

theorem pass_first : D.routePass s 0 = (.inr (.inr s.val),true) := rfl

theorem pass_letter (k : ℕ) (h : k < (D.routeWord s).length) :
    D.routePass s ⟨k+1,by rw [D.route_length]; omega⟩ =
    D.strokePass ((D.route_spec s).1.letter k h) := by
  simp only [routePass,dite_eq_left h,routeLetter]

theorem pass_last : D.routePass s (Fin.last (D.routeOcc s).length) =
    (.inr (.inr (D.pair s.val)),false) := by
  simp only [routePass,Fin.val_last,D.route_length,dite_eq_right (lt_irrefl _)]

theorem route_pass_ends (k : D.RouteIndex s) :
    D.passEnds (D.routePass s k) = (D.routeAt s k.val,D.routeAt s (k.val+1)) := by
  obtain ⟨n,hn⟩ := k
  cases n with
  | zero =>
    change D.passEnds (D.routePass s 0) = (D.routeAt s 0,D.routeAt s 1)
    rw [D.route_first_site]
    rfl
  | succ n =>
    by_cases h : n < (D.routeWord s).length
    · rw [D.pass_letter s n h]
      exact D.route_letter_ends s n h
    have eq : n+1 = (D.routeOcc s).length := by have := D.route_length s; omega
    have ek : (⟨n+1,hn⟩ : D.RouteIndex s) = Fin.last (D.routeOcc s).length := Fin.ext eq
    rw [ek,D.pass_last,Fin.val_last,D.route_last_site,D.route_last_vertex]
    rfl

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
