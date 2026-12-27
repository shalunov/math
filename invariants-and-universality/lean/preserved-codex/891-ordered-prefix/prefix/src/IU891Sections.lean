import IU891Index

/-! Sections of the shortest actual output graph. In particular the
random-to-category obstruction is stated here on the original array,
and the category-to-random obstruction on the actual prefix. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {w : Table M} {W T : Word M} {f g Y F I a t : M.obj}

def sectionAt (w : Table M) (k : N M) (g p : M.obj) :=
  graphOn M (space w k) (fun x => read M g (snoc k p x))

theorem sectionV (w : Table M) (k : N M) (g : M.obj) {a : Γ → M.obj} (h : V A a) :
    V A (fun b => sectionAt w k g (a b)) :=
  vgraph (V.const _) ((V.const g).rd (snocV (Num.const _) h.up (V.last _)))

theorem section_read (hx : M.mem x (space w k)) (g p : M.obj) :
    read M (sectionAt w k g p) x = read M g (snoc k p x) :=
  rd_graph ((V.const _).rd (snocV (Num.const _) (V.const _) (V.root M))) hx

theorem section_maps (v : Valid w n) (hk : k < n)
    (hg : Maps M (tuples w (S k)) Y g) (hp : At w k p) :
    Maps M (space w k) Y (sectionAt w k g p) :=
  maps_graph ((V.const _).rd (snocV (Num.const _) (V.const _) (V.root M)))
    fun _ hx => hg.2 _ ((mem_tuples w _ _).mpr (extend w hp (v _ hk).1 hx))

theorem section_avoids (v : Valid w n) (hk : k < n)
    (hg : Maps M (tuples w (S k)) Y g) (e : Matters w k g) :
    Big M (wordLaw w k) (fun p => Maps M (space w k) Y (sectionAt w k g p) ∧
      ∀ t, Big M (law w k) (fun x => read M (sectionAt w k g p) x ≠ t)) := by
  apply (wordUltra (valid_le v (le_of_lt hk))).mono e
  intro q hq d
  refine ⟨section_maps v hk hg ((mem_tuples w _ _).mp hq),fun t => ?_⟩
  have u := (v _ hk).2
  rcases u.decide (((V.const (sectionAt w k g q)).rd (V.root _)).eq (V.const t)) with b|b
  · exact (d ⟨t,u.mono b fun _ hx h => by rwa [section_read hx] at h⟩).elim
  · exact b

def finalSection (w : Table M) (n : N M) (Y f y : M.obj) (k : N M) (p : M.obj) :=
  sectionAt w k (canonical w n Y f y (S k)) p

theorem category_sections (v : Valid w n) (e : EndsAt w n Y f y k) (c : CategoryAt w k) :
    Big M (wordLaw w k) (fun p =>
      Maps M (IU882.Q M) Y (finalSection w n Y f y k p) ∧
      ∀ t, IU882.Comeager M (fun z => read M (finalSection w n Y f y k p) (IU882.cls z) ≠ t)) := by
  apply (wordUltra (valid_le v (le_of_lt e.1))).mono (section_avoids v e.1 e.2.1 e.2.2.2.1)
  rintro q _ ⟨m,h⟩
  rw [c.domain] at m
  exact ⟨m,fun t => (cat_event c (((V.const _).rd (V.root _)).eq (V.const _)).neg).mp (h t)⟩

theorem random_sections (v : Valid w n) (e : EndsAt w n Y f y k) (r : RandomAt w k I a) :
    Big M (wordLaw w k) (fun p =>
      Maps M (vectors M I) Y (finalSection w n Y f y k p) ∧
      ∀ t, Fair M (fun z => read M (finalSection w n Y f y k p) (vector M I a z) ≠ t)) := by
  apply (wordUltra (valid_le v (le_of_lt e.1))).mono (section_avoids v e.1 e.2.1 e.2.2.2.1)
  rintro q _ ⟨m,h⟩
  rw [r.domain] at m
  exact ⟨m,fun t => (coins_event v e.1 r (((V.const _).rd (V.root _)).eq
    (V.const _)).neg).mp (h t)⟩

/-- A wrong-type last block for a category output would produce an
actual graph on the source parameter list violating essential constancy. -/
theorem category_alternative (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.cat j) :
    let k := catIndex W T F j
    W.cat k ∨ (M.mem k.v W.tags ∧ ∃ p, At W.w k p ∧
      let g := finalSection W.w W.n (IU882.Q M) (catOutput W T F j) (baseClass M) k p
      Maps M (vectors M (W.rows k)) (IU882.Q M) g ∧
      ∀ d, Fair M (fun z => read M g (vector M (W.rows k) (read M W.params k.v) z) ≠ d)) := by
  have e := (category_bound r h).2.2
  by_cases b : M.mem (catIndex W T F j).v W.tags
  · obtain ⟨q,hq,g⟩ := (wordUltra (valid_le W.valid (le_of_lt e.1))).witness
      (random_sections W.valid e (W.random _ e.1 b))
    exact .inr ⟨b,q,(mem_tuples _ _ _).mp hq,g⟩
  · exact .inl ⟨e.1,b⟩

/-- The actual prefix and conditional graph on the category branch
of a random output, with every degree fiber meager. -/
theorem random_alternative (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (h : T.site j t) :
    let k := randIndex W T F j t
    M.mem k.v W.tags ∨ (W.cat k ∧ Big M (wordLaw W.w k) (fun p =>
      let g := finalSection W.w W.n (degrees M) (randOutput W T F j t) (degree (T.par j t)) k p
      Maps M (IU882.Q M) (degrees M) g ∧
      ∀ d, IU882.Comeager M (fun z => read M g (IU882.cls z) ≠ d))) := by
  have e := (random_bound r h).2.2
  by_cases b : M.mem (randIndex W T F j t).v W.tags
  · exact .inl b
  · exact .inr ⟨⟨e.1,b⟩,category_sections W.valid e (W.category _ e.1 b)⟩

end IU891.Ordered
