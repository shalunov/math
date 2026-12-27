import IU225IncidenceLaw
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull

/-- A fixed table for a finite-valued graph, *including* empty support.
This statement only records incidence and has no fixed-value premise. -/
theorem fixed_incidence (ad : AD M) (g : FiniteOutput A F) :
    ∃ (L : M.obj) (n : N M), (∀ s, M.mem s L → ∀ i, Has s i → i < n) ∧
      Full (fun r => ∀ a, Draw A r a →
        ∀ s, M.mem s L ↔ ∃ t, Value M F a t ∧ roots A a t = s) := by
  obtain ⟨L,fin,members,typ⟩ := Chart.constantFamily ad
    ⟨nativeNumbering A,native_numbered A⟩ (graph_finite g) (nativeBases A)
  obtain ⟨n,e⟩ := headBound fin fun s hs => (members _ hs).2
  have y := numbered_typical_to_full ad (native_numbered A)
    (P:=fun t => IU222FO.family M (nativeSites A) (nativeBases A) (graphMap M F) t = L)
    (fun u => (IU222FO.d_family (V.const _) (V.const _) (V.const _)
      (IU221FO.sampleD u _ _)).eq (V.const _)) typ
  refine ⟨L,n,e,y.mono ?_⟩
  intro r hr a v s
  change IU222FO.family M (nativeSites A) (nativeBases A) (graphMap M F) (stripeDraw A r) = L at hr
  rw [← hr,IU222FO.family_spec]
  have valEq (d) : M.mem d (IU222FO.Output M (nativeSites A) (nativeBases A)
      (graphMap M F) (stripeDraw A r)) ↔ Value M F a d := by
    rw [IU222FO.Output,sameDraw v,graph_read g v.1 v.rows]
  apply exists_congr
  intro d
  rw [valEq]
  apply and_congr_right
  intro hd
  obtain ⟨x,rfl⟩ := (graph_finite g _ (IU222FO.draw_degrees _ _ _ _)).2 _ ((valEq d).mpr hd)
  rw [IU222FO.exact_unique (IU222FO.support_spec _ _ _ _ _) (rootsExact v x),eq_comm]

/-- A block almost surely contains at least one degree computing no source
row. The quantifiers test every representative and may vary the position. -/
def Blank (A B : ListCode M) (F : M.obj) (q : N M) :=
  Full (Observe A B F (fun a b => Seen A B a b q M.empty))

theorem one_pattern (ad : AD M) (f : Arrow A B F) (hq : Has B.dom q) :
    ∃ (L : M.obj) (n : N M), (∀ s, M.mem s L → ∀ i, Has s i → i < n) ∧
      Full (Observe A B F (fun a b => ∀ s, M.mem s L ↔ Seen A B a b q s)) := by
  obtain ⟨R,g,e⟩ := relation f hq
  obtain ⟨L,n,k,w⟩ := fixed_incidence ad g
  refine ⟨L,n,k,w.mono ?_⟩
  intro r u a ha b hb s
  rw [u _ ha]
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨y,hy,rfl⟩ := (e _ ha.1 ha.rows _ hb _).mp hd
    exact ⟨y,hy,h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨_,(e _ ha.1 ha.rows _ hb _).mpr ⟨y,hy,rfl⟩,h⟩

/-- Build the positive table when the empty head is not a full event. No
assumption about exceptional output tuples is required. -/
theorem positive_table (ad : AD M) (f : Arrow A B F)
    (k : ∀ q, Has B.dom q → ¬ Blank A B F q) : ∃ H, Heads A B F H := by
  let valid := fun q s => Has B.dom q ∧ s ≠ M.empty ∧
    Full (Observe A B F (fun a b => Seen A B a b q s))
  let P := fun z => ∃ (q : N M) (s : M.obj), z = M.ordered q.v s ∧ valid q s
  obtain ⟨H,t⟩ := sep (pairSpace M M.omega (M.power M.omega)) (p:=P) (by
    unfold P valid Has Full Observe Image Seen InRow
    repeat' first | with_reducible apply rootsV | with_reducible apply rowsD
                  | with_reducible apply orbitV | with_reducible apply drawD
                  | with_reducible apply budgetD | with_reducible apply coversD | wstep)
  have sub (q s) (hs : Active M H q s) : valid q s := by
    obtain ⟨j,w,e,p⟩ := ((t _).mp hs).2
    obtain ⟨l,rfl⟩ := op_inj (M:=M) e
    exact N.ext l ▸ p
  have rowData (q) (hq : Has B.dom q) :
      (∃ n, ∀ s, Active M H q s → ∀ i, Has s i → i < n) ∧
      Full (Observe A B F (Pattern A B H q)) := by
    obtain ⟨L,n,bnd,e⟩ := one_pattern ad f hq
    have eq (s) : Active M H q s ↔ M.mem s L := by
      constructor
      · intro a
        obtain ⟨r,u,v⟩ := inhabit (meet e (sub _ _ a).2.2)
        obtain ⟨b,hb⟩ := draw_exists A r
        obtain ⟨c,hc⟩ := image_exists f hb
        exact (u b hb c hc s).mpr (v b hb c hc)
      intro h
      have full := e.mono (Q:=Observe A B F (fun a b => Seen A B a b q s))
        (fun _ u a ha b hb => (u _ ha _ hb s).mp h)
      have ne : s ≠ M.empty := fun w => k q hq (by subst s; exact full)
      obtain ⟨a,b,_,_,y,_,rfl⟩ := takeSample f full
      exact (t _).mpr ⟨pairMem q.ok ((M.power_spec _ _).mpr (roots_sub A a (get b y))),
        q,_,rfl,hq,ne,full⟩
    exact ⟨⟨n,fun s hs => bnd s ((eq s).mp hs)⟩,e.mono fun _ g a ha b hb s =>
      (eq s).trans (g a ha b hb s)⟩
  exact ⟨H,fun q s h => (sub q s h).1,fun q hq => (rowData q hq).1,
    fun q h => (sub q _ h).2.1 rfl,fun q hq => (rowData q hq).2⟩

end IU225.Necessity
