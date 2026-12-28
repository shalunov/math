import IU13BCorrectionOpen

namespace IU13B.ModelBT.Wadge.Projective.Short
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U r K f b z p q x y u v : M.obj}
set_option maxHeartbeats 1200000

/-! The two questions share the name for the generic tuple, the
membership test, first map, universal relation and Borel reading.
Only the polarity of the last atomic test varies. -/
def sign (yes : Bool) (p : Prop) := if yes then p else ¬p

def query (yes : Bool) : Formula :=
  Syntax.both (.mem 0 1) (Syntax.both (Syntax.entry 2 3 4)
    (if yes then Syntax.entry 5 6 3 else .imp (Syntax.entry 5 6 3) .bot))

def params {X : Type} (r K f u v U b : X) : ℕ → X :=
  push r (push K (push f (push u (push v (push U (fun _ => b))))))

theorem syntax_iff (N : ZFCModel.{0}) (yes : Bool) (s : ℕ → N.obj) :
    (query yes).holds N.mem s ↔ N.mem (s 0) (s 1) ∧ N.atPair (s 2) (s 3) (s 4) ∧
      sign yes (N.atPair (s 5) (s 6) (s 3)) := by
  have h := Syntax.holds_both N.toSets s
  have t := Syntax.holds_entry N.toSets s N.laws
  cases yes
  · change (Syntax.both (.mem 0 1) (Syntax.both (Syntax.entry 2 3 4)
      (.imp (Syntax.entry 5 6 3) .bot))).holds N.mem s ↔ _ ∧ _ ∧ ¬_
    rw [h,h,t]
    exact and_congr Iff.rfl (and_congr Iff.rfl (not_congr (t 5 6 3)))
  change (Syntax.both (.mem 0 1) (Syntax.both (Syntax.entry 2 3 4)
    (Syntax.entry 5 6 3))).holds N.mem s ↔ _ ∧ _ ∧ _
  rw [h,h,t,t]
  rfl

def Ask (L : Presentation P) {G : Set M.obj} (g : Generic P G) (yes : Bool)
    (r K f U b x y : M.obj) :=
  let E := extension L g
  E.mem (g.name r) (g.name K) ∧ E.atPair (g.name f) (check L g x) (check L g y) ∧
    sign yes (E.atPair (g.name U) (g.name b) (check L g x))

def Can (M : ZFCModel.{0}) (yes : Bool) (C E r K f U b x y : M.obj) :=
  ∃ u v p, Checked M C x u ∧ Checked M C y v ∧ M.mem p C ∧
    Interpret M E (params r K f u v U b) (query yes) p

theorem dCan (M : ZFCModel.{0}) (yes : Bool) (C E r K f U b x y : ℕ) :
    M.D (fun s => Can M yes (s C) (s E) (s r) (s K) (s f) (s U) (s b) (s x) (s y)) := by
  unfold Can
  apply D.some
  apply D.some
  apply D.some
  apply D.both (dChecked M (C+3) (x+3) 2)
  apply D.both (dChecked M (C+3) (y+3) 1)
  apply D.both (D.atom M 0 (C+3))
  apply (dInterpret M (query yes) (E+3) 0 (params (r+3) (K+3) (f+3) 2 1 (U+3) (b+3))).congr
  intro s
  have e : (fun i => s (params (r+3) (K+3) (f+3) 2 1 (U+3) (b+3) i)) =
      params (s (r+3)) (s (K+3)) (s (f+3)) (s 2) (s 1) (s (U+3)) (s (b+3)) := by
    funext i
    rcases i with _|_|_|_|_|_|i <;> rfl
  rw [e]

theorem reading (yes : Bool) (r K f U b : M.obj) (hu : Checked M L.carrier x u)
    (hv : Checked M L.carrier y v) :
    Ask L g yes r K f U b x y ↔
    ∃ p ∈ G, Interpret M L.edges (params r K f u v U b) (query yes) p := by
  rw [←satisfaction L g]
  apply Iff.trans _ (syntax_iff (extension L g) yes (g.name ∘ params r K f u v U b)).symm
  unfold Ask
  rw [check_eq L g hu,check_eq L g hv]
  rfl

theorem can_iff [Countable M.obj] (yes : Bool) (r K f U b x y : M.obj) :
    Can M yes L.carrier L.edges r K f U b x y ↔ ∃ G, ∃ g : Generic P G, Ask L g yes r K f U b x y := by
  constructor
  · rintro ⟨u,v,p,hu,hv,hp,l⟩
    obtain ⟨G,g,m⟩ := generate P ((L.valid _).mp hp)
    exact ⟨G,g,(reading L g yes r K f U b hu hv).mpr ⟨p,m,l⟩⟩
  rintro ⟨G,g,h⟩
  obtain ⟨u,hu⟩ := labels_total M L.carrier x
  obtain ⟨v,hv⟩ := labels_total M L.carrier y
  obtain ⟨p,hp,t⟩ := (reading L g yes r K f U b hu hv).mp h
  exact ⟨u,v,p,hu,hv,(L.valid _).mpr (g.valid _ hp),t⟩

end IU13B.ModelBT.Wadge.Projective.Short
