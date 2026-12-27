import IU8111Content
/-! Simultaneous internal coding of all dyadic cone covers. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


/-- Countable choice of numerical sequences. The relation is required
to have a first-order definition and the output is a single model set. -/
def SequenceChoice (M : Model.{u}) :=
  ∀ (P : N M → Fn M → Prop), DefRel M P →
    (∀ i, ∃ f, Inside f ∧ P i f) → ∃ G : M.obj, ∀ i, P i (row M G i)

theorem ad_choice (ad : AD M) : SequenceChoice M :=
  fun _ d e => choice_sequence ad d e

theorem selectReal (ac : SequenceChoice M) {P : N M → Real M → Prop}
    (d : ChoiceDef M P) (h : ∀ i, ∃ a, P i a) :
    ∃ G : M.obj, ∀ i, P i (entry M G i) := by
  apply ac (fun i t => P i (tape t)) (fun u v => d u v.tape)
  intro i
  obtain ⟨a,p⟩ := h i
  have w : tape (bit a) = a := Real.by_bit fun n =>
    ((bitIn a).bit_tape n).trans (bit_bool _ _)
  exact ⟨bit a,bitIn a,w.symm ▸ p⟩

theorem pack {f : N M → Fn M}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j →
      Num A (fun z => f (i z) (j z))) :
    ∃ c : Real M, ∀ b : Real M, TLe c b → ∀ i, Computes (bit b) (f i) := by
  let g := fun n : N M => f (lo n) (hi n)
  have ig : Inside g := graph_exists
    (d (Num.norm (V.root M)).lo (Num.norm (V.root M)).hi)
  refine ⟨code g,fun b h i => ?_⟩
  exact ((codeRead ig h).ap ((Computes.kon i).pair Computes.ident)).cong
    (fun n => by simp only [g,lo_cp,hi_cp])

theorem upper (ac : SequenceChoice M) (F : M.obj) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a, OuterCap M F k a → LocalCap M F b k a := by
  let P := fun i : N M => fun U : Real M =>
    OuterCap M F (lo i) (hi i) → (∃ r, Beyond M F r U) ∧ Cap U (lo i) (hi i)
  have dp : ChoiceDef M P := by
    intro Γ A i x a u
    apply D.imp (outerD F a.lo a.hi)
    apply D.and _ (capD u a.lo a.hi)
    apply D.exR
    exact beyondD F (RV.view (V.last A)) u.up
  have ep (i) : ∃ U, P i U := by
    by_cases h : OuterCap M F (lo i) (hi i)
    · obtain ⟨r,U,u,v⟩ := h
      exact ⟨U,fun _ => ⟨⟨r,u⟩,v⟩⟩
    exact ⟨view M M.empty,fun e => (h e).elim⟩
  obtain ⟨G,u⟩ := selectReal ac dp ep
  let Q := fun i : N M => fun r : Real M =>
    OuterCap M F (lo i) (hi i) → Beyond M F r (entry M G i)
  have dq : ChoiceDef M Q := fun a r =>
    (outerD F a.lo a.hi).imp (beyondD F r (entryD (V.const G) a))
  have eq (i) : ∃ r, Q i r := by
    by_cases h : OuterCap M F (lo i) (hi i)
    · obtain ⟨r,z⟩ := (u i h).1
      exact ⟨r,fun _ => z⟩
    exact ⟨view M M.empty,fun e => (h e).elim⟩
  obtain ⟨H,v⟩ := selectReal ac dq eq
  obtain ⟨s,hs⟩ := pack (M:=M) (f:=fun i => names (entry M G i))
    (fun a n => namesD (entryD (V.const G) a) n)
  obtain ⟨t,ht⟩ := pack (M:=M) (f:=fun i => bit (entry M H i))
    (fun a n => bitD (entryD (V.const H) a) n)
  refine ⟨join s t,fun b hb k a h => ?_⟩
  have e : OuterCap M F (lo (cp k a)) (hi (cp k a)) := by rwa [lo_cp,hi_cp]
  have r := (u _ e).2
  rw [lo_cp,hi_cp] at r
  exact ⟨_,v _ e b (ht b ((join_r _ _).trans hb) _),
    admissible_of_names (hs b ((join_l _ _).trans hb) _),r⟩

theorem upper_cut (ac : SequenceChoice M) (F : M.obj) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a, Delta M F k a → Sb M F b k a := by
  obtain ⟨c,h⟩ := upper ac F
  exact ⟨c,fun b hb _ _ ⟨t,l,r,p⟩ => ⟨t,l,r,h b hb _ _ p⟩⟩

end IU8111
