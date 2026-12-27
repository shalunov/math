import IU225Escape
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Avoid
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {A B : ListCode M} {U K d : M.obj}
theorem lowerEscape {P : Real M → Prop} (h : Full P) (y : N M) (z : Real M) :
    ∃ r, P r ∧ ¬ TLe (row r y) z := by
  obtain ⟨r,p,k⟩ := escape h y _ (IU863.roster_internal (bitIn z))
  refine ⟨r,p,fun e => ?_⟩
  obtain ⟨c,w⟩ := IU863.roster_hit e
  exact k c w

/-- A single bound in the model for all degree entries in a finite row.
Entries without a real representative impose no requirement. -/
theorem boundRow (a : M.obj) (p n : N M) :
    ∃ z : Real M, ∀ i, i < n → ∀ x : Real M, get a (cp p i) = degree x → TLe x z := by
  apply D.ind (r:=fun n => ∃ z : Real M, ∀ i, i < n →
    ∀ x : Real M, get a (cp p i) = degree x → TLe x z) _ _ _ n
  · wfo
  · exact ⟨view M M.empty,fun _ k => (lt0 _ k).elim⟩
  rintro i ⟨z,h⟩
  by_cases u : ∃ x : Real M, get a (cp p i) = degree x
  · obtain ⟨r,e⟩ := u
    refine ⟨join z r,fun j hj x hx => ?_⟩
    rcases ltS.mp hj with rfl|l
    · exact (sameDegree (hx.symm.trans e)).trans (join_r z r)
    · exact (h _ l _ hx).trans (join_l z r)
  refine ⟨z,fun j hj x hx => ?_⟩
  rcases ltS.mp hj with rfl|l
  · exact (u ⟨_,hx⟩).elim
  · exact h _ l _ hx

/-- Exact branch fair law. No determinacy, sections or zero-one premise. -/
theorem noHit (B : ListCode M) (y : N M) (a : M.obj) (n : N M) :
    ¬ Full (Hit B y a n) := by
  intro h
  obtain ⟨z,u⟩ := boundRow a (lo y) n
  obtain ⟨r,⟨i,hi,e⟩,v⟩ := lowerEscape h y z
  exact v ((join_r (B.baseAt (lo y)) (row r y)).trans (u i hi _ e.symm))

theorem noAtom (B : ListCode M) (y : N M) (z : Real M) :
    ¬ Full (fun r => sample B r y = degree z) := by
  intro h
  obtain ⟨r,e,v⟩ := lowerEscape h y z
  exact v ((join_r (B.baseAt (lo y)) (row r y)).trans (sameDegree e))

theorem marked (h : PrincipalOld B K) (y) (hy : B.Pos y) : Has K y := by
  apply Classical.byContradiction
  intro u
  obtain ⟨old,_,p⟩ := h
  apply noHit B y old (B.len (lo y))
  apply p.mono
  rintro r ⟨g,v,_,e⟩
  have t := v.maps y hy
  have l := v.same y hy
  refine ⟨hi (g y),by rw [← l]; exact t.2.2,?_⟩
  rw [show cp (lo y) (hi (g y)) = g y from
    (congrArg (fun p => cp p (hi (g y))) l.symm).trans t.1]
  exact e y hy u

theorem finish (h : Marked A B U K d) : Match A B U d := by
  have e := marked h.residual
  exact ⟨h.sub,h.stable,fun x hx => h.target _ (h.maps _ hx),h.legal,
    fun y hy => h.onto y (e y hy),fun y hy => h.finite y (e y hy),
    fun g hg => (h.equiv g hg).imp fun _ t => ⟨t.1,t.2.2⟩⟩

theorem necessary (e : PrincipalExtraction A B) (h : RKImage A B) :
    ∃ d v, Numeric A B d v := by
  obtain ⟨f,u,p⟩ := h
  obtain ⟨_,_,_,w⟩ := e f u p
  exact (numeric_iff _ _).mp (finish w).extract

theorem iff_numeric (e : PrincipalExtraction A B) (t : ProductTransport A B) :
    RKImage A B ↔ ∃ d v, Numeric A B d v :=
  ⟨necessary e,fun h => ((numeric_iff _ _).mpr h).elim (sufficient t)⟩

theorem reduce (M : Model.{u})
    (e : AD M → ∀ A B : ListCode M, PrincipalExtraction A B)
    (t : AD M → ∀ A B : ListCode M, ProductTransport A B) :
    PrintedNumeric M := fun ad A B => iff_numeric (e ad A B) (t ad A B)
end IU225.Avoid
