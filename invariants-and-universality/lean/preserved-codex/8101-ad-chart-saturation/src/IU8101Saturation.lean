import IU8101Forward

/-! Read the public disjoint graphs on the actual product. Saturation
uses the internal union of the slot preimages. -/
open IU16410 IU823FO IU8111 IU8111DC.LN
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4900

def Entry (M : Model.{u}) (Dm C I G : M.obj) (i : N M) (x y : M.obj) :=
  (triple M).test (read M G i.v) (play (packed M Dm C I x),packed M Dm C I y)

def Hit (M : Model.{u}) (X Dm C I G U : M.obj) (i : N M) (x : M.obj) :=
  ∃ y, M.mem y (Part M X I) ∧ Entry M Dm C I G i x y ∧ M.mem y U

theorem entryD (Dm C I G : M.obj) {i : Γ → N M} {x y : Γ → M.obj}
    (n : Num A i) (u : V A x) (v : V A y) :
    D A (fun z => Entry M Dm C I G (i z) (x z) (y z)) :=
  ((playerV Dm C I u).ord (packedV Dm C I v).v).mem ((V.const G).rd n.v)

theorem hitD (X Dm C I G U : M.obj) : IU8111DC.FamilyD (Hit M X Dm C I G U) := by
  intro Γ A i x n u
  apply D.ex
  let y := V.last A
  exact (y.mem (V.const _)).and ((entryD Dm C I G n.up u.up y).and (y.mem (V.const _)))

variable {X Dm C R E I G H U x y : M.obj} {n : N M}

theorem slot_test (h : CBER M X Dm C R E) (a : M.sub I (initial M n.v))
    (g : Enumeration (Joint M X Dm C R E I) G H) (i : N M)
    (b : (product M X Dm I).Borel ((product M X Dm I).test U)) :
    Test (product M X Dm I) (Hit M X Dm C I G U i) := by
  have sub : M.sub I M.omega := fun j t => prefix_sub n j (a j t)
  have k := (inverse_product (right_stream M) h.codes a b).borel
  have l := forward_product h.codes I (g.readback i _ k)
  apply test_of_borel (hitD _ _ _ _ _ _ (Num.const i) (V.root M))
  intro S σ
  obtain ⟨W,r,t⟩ := l S σ
  refine ⟨W,r,fun z => (t z).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,e,w,m⟩
    let u := unpack M X Dm C I s.v
    have v : ArrayTest M Dm C R I s.v := by
      exact (right_at (play (packed M Dm C I z.val),s)) ▸ w
    have j : M.mem u U := Eq.mp (congrArg (fun r => M.mem (unpack M X Dm C I r) U)
      (right_at (play (packed M Dm C I z.val),s))) m
    obtain ⟨hu,eq⟩ := array_spec h.codes sub s.sub v
    have es : packed M Dm C I u = s := Real.ext eq
    exact ⟨u,hu,by unfold Entry; rw [es]; exact e,j⟩
  · rintro ⟨u,hu,e,j⟩
    refine ⟨packed M Dm C I u,e,?_⟩
    have w : ArrayTest M Dm C R I (pack M Dm C I u) ∧
        M.mem (unpack M X Dm C I (pack M Dm C I u)) U :=
      ⟨packed_array h.codes hu,by rwa [unpack_pack h.codes sub hu]⟩
    exact Eq.mpr (congrArg (fun r => ArrayTest M Dm C R I r ∧ M.mem (unpack M X Dm C I r) U)
      (right_at (play (packed M Dm C I z.val),packed M Dm C I u))) w

def Sat (M : Model.{u}) (X E I U x : M.obj) :=
  ∃ y, M.mem y (Part M X I) ∧ q M X E I x = q M X E I y ∧ M.mem y U

theorem satD (X E I U : M.obj) : D (base M) (Sat M X E I U) := by
  unfold Sat
  repeat' first | with_reducible apply qV | fo1

theorem sat_iff (h : CBER M X Dm C R E) (a : M.sub I M.omega)
    (g : Enumeration (Joint M X Dm C R E I) G H)
    (hx : M.mem x (Part M X I)) (U : M.obj) :
    Sat M X E I U x ↔ ∃ i : N M, Hit M X Dm C I G U i x := by
  constructor
  · rintro ⟨y,hy,qy,t⟩
    obtain ⟨i,u⟩ := (graph_coverage h a g hx hy).mp qy
    exact ⟨i,y,hy,u,t⟩
  · rintro ⟨i,y,hy,b,t⟩
    exact ⟨y,hy,(graph_coverage h a g hx hy).mpr ⟨i,b⟩,t⟩

theorem saturation_test (ad : AD M) (h : CBER M X Dm C R E)
    (a : M.sub I (initial M n.v)) (b : (product M X Dm I).Borel ((product M X Dm I).test U)) :
    Test (product M X Dm I) (Sat M X E I U) := by
  obtain ⟨G,H,g⟩ := finite_graphs ad h n a
  have sub : M.sub I M.omega := fun j t => prefix_sub n j (a j t)
  exact (test_ex (hitD _ _ _ _ _ _) (fun i => slot_test h a g i b)).on_chart
    (satD _ _ _ _) (fun x => (sat_iff h sub g x.property U).symm)

/-- Line 1549 of the printed proof, on every internally finite
subblock, with the exact saturated set as a model object. -/
theorem finite_saturation (ad : AD M) (h : CBER M X Dm C R E)
    (a : M.sub I (initial M n.v)) (b : (product M X Dm I).Borel ((product M X Dm I).test U)) :
    ∃ W, M.sub W (Part M X I) ∧ (product M X Dm I).Borel ((product M X Dm I).test W) ∧
      ∀ x, M.mem x (Part M X I) → (M.mem x W ↔
        ∃ y, M.mem y (Part M X I) ∧ q M X E I x = q M X E I y ∧ M.mem y U) := by
  have k := saturation_test ad h a b
  let B := product M X Dm I
  refine ⟨cut B (Sat M X E I U),cut_sub _ k.1,?_,fun x hx => cut_iff B k.1 ⟨x,hx⟩⟩
  exact Eq.mpr (congrArg B.Borel (funext fun z => propext (cut_iff B k.1 z))) k.borel

end IU8101.FO
