import IU1077BankPermutation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Read the unique checked word itself, in the direction starting at a. -/
def returnWord (a : D.Address) : List (Hue × D.Occ) := (D.pair_certificate a).exists.choose

def bankHops (a : D.Address) := (D.returnWord a).length / 2

def returnIndex (a : D.Address) := D.bankHops a + 1

theorem returnWord_read (a : D.Address) :
    let w := D.returnWord a
    D.Follows (D.site a) w (D.site (D.pair a)) ∧
    w.map Prod.fst = colours (D.bankHops a) ∧ w.length = 2 * D.bankHops a + 1 ∧
    (D.site a :: w.map Prod.snd).Nodup ∧ w.length < D.ports.length ∧
    (∀ i ∈ w.map Prod.snd, i ≠ D.site (D.pair a) → D.StemOcc i) := by
  obtain ⟨p,⟨n,c,l⟩,nd,b,h,_⟩ := (D.pair_certificate a).exists.choose_spec
  have e : D.bankHops a = n := by
    unfold bankHops returnWord
    omega
  rw [e]
  exact ⟨p,c,l,nd,b,h⟩

theorem returnChain (a : D.Address) :
    D.Chain (D.site a) (D.returnWord a) (D.site (D.pair a)) :=
  (D.returnWord_read a).1.toChain (D.returnWord_read a).2.1

theorem returnWord_unique (a b : D.Address) (w : List (Hue × D.Occ)) (n : ℕ)
    (p : D.Follows (D.site a) w (D.site b)) (hc : w.map Prod.fst = colours n) :
    b = D.pair a ∧ w = D.returnWord a ∧ n = D.bankHops a := by
  have h := p.toChain hc
  have e := h.identifies
  subst b
  have ew : w = D.returnWord a := h.history (D.site_free a) (D.returnChain a)
  subst w
  have l := (D.returnWord_read a).2.2.1
  have len : (colours n).length = 2*n+1 := by
    clear hc
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Hue.raw :: Hue.bank :: colours n).length = _
      simp only [List.length_cons,ih]
      omega
  rw [← hc,List.length_map] at len
  exact ⟨rfl,rfl,by omega⟩

def isRaw : Hue → Bool
  | .raw => true
  | .bank => false

theorem colour_counts (n : ℕ) :
    (colours n).countP isRaw = n+1 ∧
    (colours n).countP (fun c => !isRaw c) = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change (Hue.raw :: Hue.bank :: colours n).countP isRaw = _ ∧
      (Hue.raw :: Hue.bank :: colours n).countP (fun c => !isRaw c) = _
    simp only [List.countP_cons,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem returnIndex_counts (a : D.Address) :
    let cs := (D.returnWord a).map Prod.fst
    cs.countP isRaw = D.returnIndex a ∧
    cs.countP (fun c => !isRaw c) = D.bankHops a ∧
    D.returnIndex a = D.bankHops a + 1 ∧ 0 < D.returnIndex a ∧
    2 * D.returnIndex a ≤ D.ports.length := by
  obtain ⟨_,c,l,_,b,_⟩ := D.returnWord_read a
  dsimp only
  rw [c]
  exact ⟨(colour_counts _).1,(colour_counts _).2,rfl,Nat.succ_pos _,by unfold returnIndex; omega⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
