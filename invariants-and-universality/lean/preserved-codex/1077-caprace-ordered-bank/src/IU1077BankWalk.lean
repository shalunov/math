import IU1077BankSimple
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Evaluation of an arbitrary word in the two-colour incidence graph.
Each letter keeps the colour even for edges with identical endpoints. -/
def Follows (u : D.Occ) : List (Hue × D.Occ) → D.Occ → Prop
  | [],v => u = v
  | (c,z)::w,v => D.Stroke c u z ∧ Follows z w v

def colours (n : ℕ) : List Hue := .raw :: (List.replicate n [Hue.bank,Hue.raw]).flatten

variable {D} {i j k l : D.Occ} {w v : List (Hue × D.Occ)}

theorem Follows.concat (p : D.Follows i w j) (q : D.Follows j v k) :
    D.Follows i (w ++ v) k := by
  induction w generalizing i with
  | nil =>
    rw [Follows] at p
    subst i
    exact q
  | cons e w ih =>
    obtain ⟨c,z⟩ := e
    rw [Follows] at p
    rw [List.cons_append,Follows]
    exact ⟨p.1,ih p.2⟩

theorem Chain.follows (p : D.Chain i w j) : D.Follows i w j := by
  induction p with
  | first d => rw [Follows,Follows]; exact ⟨d,rfl⟩
  | append _ e d ih =>
    apply ih.concat
    rw [Follows,Follows,Follows]
    exact ⟨e,d,rfl⟩

theorem Chain.colours_read (p : D.Chain i w j) :
    ∃ n, w.map Prod.fst = colours n ∧ w.length = 2*n+1 := by
  induction p with
  | first => exact ⟨0,rfl,rfl⟩
  | append _ _ _ ih =>
    obtain ⟨n,hc,hl⟩ := ih
    refine ⟨n+1,?_,?_⟩
    · rw [List.map_append,hc,colours,colours,List.replicate_succ',List.flatten_append]
      simp
    simp only [List.length_append,List.length_cons,List.length_nil]; omega

theorem Chain.prepend (p : D.Chain k w l) (d : D.RawStep i j) (e : D.BankStep j k) :
    D.Chain i ((.raw,j)::(.bank,k)::w) l := by
  induction p with
  | first t => exact (Chain.first d).append e t
  | append _ b t ih => exact ih.append b t

/-- Every alternating coloured walk beginning and ending raw is accounted for. -/
theorem Follows.toChain (p : D.Follows i w j) {n : ℕ} (hw : w.map Prod.fst = colours n) :
    D.Chain i w j := by
  induction n generalizing i w with
  | zero =>
    rcases w with _|⟨⟨c,u⟩,w⟩
    · cases hw
    change c :: w.map Prod.fst = [Hue.raw] at hw
    obtain ⟨rfl,hn⟩ := List.cons.inj hw
    have he := List.map_eq_nil_iff.mp hn
    subst w
    rw [Follows,Follows] at p
    obtain ⟨d,rfl⟩ := p
    exact .first d
  | succ n ih =>
    rcases w with _|⟨⟨c,u⟩,_|⟨⟨b,v⟩,w⟩⟩
    · cases hw
    · cases hw
    change c :: b :: w.map Prod.fst = Hue.raw :: Hue.bank :: colours n at hw
    obtain ⟨rfl,hs⟩ := List.cons.inj hw
    obtain ⟨rfl,ht⟩ := List.cons.inj hs
    rw [Follows,Follows] at p
    exact (ih p.2.2 ht).prepend p.1 p.2.1

theorem Chain.interior (p : D.Chain i w j) {s : D.Occ}
    (hs : s ∈ w.map Prod.snd) (hne : s ≠ j) : D.StemOcc s := by
  induction p with
  | first =>
    simp only [List.map_singleton,List.mem_singleton] at hs
    exact (hne hs).elim
  | @append w j k l p e d ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hs
    rcases hs with h|rfl|rfl
    · by_cases he : s = j
      · subst s
        exact (D.bank_domain _).mp ⟨_,e⟩
      exact ih h he
    · exact (D.bank_domain _).mp ⟨_,e.symm⟩
    exact (hne rfl).elim

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
