import IU8101PBoxes
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I μ ν ξ U : M.obj}

def bitPattern (M : Model.{u}) (Dm C I : M.obj) (n : N M) (r : Real M) (i : N M) (x : M.obj) :=
  M.mem i.v I → ∀ j : N M, cp i j < n →
    (M.mem (cp i j).v r.v ↔ M.mem j.v (code M (read M Dm i.v) (read M C i.v) x))

theorem bitPatternD (Dm C I : M.obj) (n : N M) (r : Real M) {i : Γ → N M} {x : Γ → M.obj}
    (a : Num A i) (v : V A x) : D A (fun t => bitPattern M Dm C I n r (i t) (x t)) := by
  apply D.imp (a.v.mem (V.const _))
  apply D.allN
  have j := Num.norm (V.last A)
  exact ((a.up.cp j).lt (Num.const _)).imp (((a.up.cp j).v.mem (V.const _)).iff
    (j.v.mem (codeV ((V.const _).rd a.up.v) ((V.const _).rd a.up.v) v.up)))

theorem bitPatternTest (p : Codes M X Dm C R) (I : M.obj) (n : N M) (r : Real M) (i : N M) :
    Test (space M (read M X i.v) (read M Dm i.v)) (bitPattern M Dm C I n r i) := by
  apply (test_const _ _).imp
  apply test_all
  · exact fun j v => (((Num.const _).cp j).lt (Num.const _)).imp
      ((((Num.const _).cp j).v.mem (V.const _)).iff (j.v.mem (codeV (V.const _) (V.const _) v)))
  exact fun j => (test_const _ _).imp ((test_const _ _).iff ((code_stream (p.atCoord i)).bits j))

theorem match_rows (p : Codes M X Dm C R) (I : M.obj) (n : N M) (r : Real M) :
    ∃ G, Factors M X Dm I G ∧ ∀ (i : N M) x,
      M.mem x (read M G i.v) ↔ M.mem x (read M X i.v) ∧ bitPattern M Dm C I n r i x := by
  let F := fun i : N M => Chart.part M (read M X i.v) (bitPattern M Dm C I n r i)
  have v : V (base M) (fun z => F (asN M z)) := by
    have i := Num.norm (V.root M)
    apply vPart ((V.const _).rd i.v)
    exact bitPatternD _ _ _ _ _ i.up.up (V.last _)
  let G := tab M M.omega fun z => F (asN M z)
  obtain ⟨a,b⟩ := tab_spec M.omega v
  have e (i : N M) : read M G i.v = F i := by unfold G;rw [b _ i.ok,asN_v]
  have h (i : N M) (x : M.obj) :
      M.mem x (read M G i.v) ↔ M.mem x (read M X i.v) ∧ bitPattern M Dm C I n r i x := by
    rw [e]
    exact Chart.part_spec (bitPatternTest p I n r i).1 _
  refine ⟨G,⟨a,fun i => ?_,fun i l => ?_⟩,h⟩
  · rw [e]
    exact event_cut (bitPatternTest p I n r i)
  exact M.ext _ _ fun x => (h i x).trans (and_iff_left (fun u => (l u).elim))

theorem cylinder_bits (M : Model.{u}) (Dm C I x : M.obj) (n : N M) (r : Real M) :
    M.mem (pack M Dm C I x) (TapeCylinder M n r) ↔
      ∀ k : N M, k < n → (M.mem k.v r.v ↔ PackedBits M Dm C I x k) := by
  change M.mem (packed M Dm C I x).v _ ↔ _
  rw [tapeCylinder_spec,view_eq,and_iff_right ((IU882.C_spec _).mpr ⟨_,rfl⟩)]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [←pack_bit]
  constructor
  · intro h
    exact IU821FO.bit_one.symm.trans ((iff_of_eq (congrArg (fun b => b = (1 : N M)) h)).trans IU821FO.bit_one)
  intro h
  unfold bit
  change (if M.mem k.v r.v then (1 : N M) else 0) = (if M.mem k.v (pack M Dm C I x) then 1 else 0)
  simp only [h]

theorem cylinder_rect (p : Codes M X Dm C R) (I : M.obj) (n : N M) (r : Real M) :
    let B := back M (Part M X I) (pack M Dm C I) (TapeCylinder M n r)
    B = M.empty ∨ ∃ G, Factors M X Dm I G ∧ B = rect M X I G n := by
  have d : Internal M (pack M Dm C I) := (pi_stream p I).defn
  by_cases a : ∀ k : N M, k < n → M.mem k.v r.v → M.mem (lo k).v I
  · obtain ⟨G,g,h⟩ := match_rows p I n r
    refine Or.inr ⟨G,g,?_⟩
    apply M.ext
    intro x
    rw [back_spec d,cylinder_bits,rect_spec]
    apply and_congr_right
    intro hx
    have b := ((mem_part _ _ _ _).mp hx).2
    constructor
    · intro l i _ hi
      apply (h i _).mpr
      refine ⟨b _ hi,fun _ j hj => ?_⟩
      have v := l (cp i j) hj
      rwa [PackedBits,lo_cp,hi_cp,and_iff_right hi] at v
    intro v k hk
    by_cases u : M.mem (lo k).v I
    · have e := cp_undo_internal k
      have y : cp (lo k) (hi k) < n := by rwa [e]
      have l := ((h _ _).mp (v _ (llt (cpL _ _) y) u)).2 u (hi k) y
      rw [e] at l
      rwa [PackedBits,and_iff_right u]
    exact iff_of_false (fun b => u (a k hk b)) (fun b => u b.1)
  left
  apply M.ext
  intro x
  rw [back_spec d,cylinder_bits]
  exact iff_of_false (fun t => a (fun k l b => ((t.2 k l).mp b).1)) (M.empty_spec _)

def packedLaw (M : Model.{u}) (X Dm C I μ : M.obj) :=
  push M (Part M X I) (ActualBorel M) μ (pack M Dm C I)

theorem packed_law (p : Codes M X Dm C R) (m : ChartLaw (piChart M X Dm I) μ) :
    BorelProbability M (packedLaw M X Dm C I μ) :=
  native_law.mp (push_law m (borel_empty M) (actualBorel_sigma M).2.1 (pi_stream p I).defn
    (fun _ _ => (IU882.C_spec _).mpr ⟨packed M _ _ _ _,rfl⟩) (fun _ => stream_native (pi_stream p I)))

theorem packed_read (p : Codes M X Dm C R) (I μ : M.obj) (u : Native M U) :
    read M (packedLaw M X Dm C I μ) U = read M μ (back M (Part M X I) (pack M Dm C I) U) :=
  (push_spec (pi_stream p I).defn _ _ _).2 _ u

theorem pi_generated (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (e : Event (piChart M X Dm I) U) :
    ∃ E, Native M E ∧ back M (Part M X I) (pack M Dm C I) E = U := by
  have t := pi_inverse (identity_stream M) p a e.2
  have j := event_cut t
  refine ⟨_,real_native j.1 j.2,?_⟩
  apply M.ext
  intro x
  rw [back_spec (pi_stream p I).defn]
  by_cases hx : M.mem x (Part M X I)
  · rw [and_iff_right hx]
    apply (cut_iff (reals M) t.1 (packed M Dm C I x)).trans
    change ArrayTest M Dm C R I (pack M Dm C I x) ∧ M.mem (unpack M X Dm C I (pack M Dm C I x)) U ↔ _
    rw [and_iff_right (packed_test p hx),unpack_pack p a hx]
  exact iff_of_false (fun h => hx h.1) (fun h => hx (e.1 _ h))

theorem product_unique (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (m : ProductLaw M X Dm μ I ν) (v : ProductLaw M X Dm μ I ξ) : ν = ξ := by
  have y : packedLaw M X Dm C I ν = packedLaw M X Dm C I ξ := by
    apply probability_eq_of_cylinders (packed_law p m.1) (packed_law p v.1)
    intro n r
    rw [packed_read p _ _ (native_borel_cylinder n r),packed_read p _ _ (native_borel_cylinder n r)]
    rcases cylinder_rect p I n r with h|⟨G,g,h⟩
    · rw [h,m.1.empty,v.1.empty]
    rw [h,m.2 G g,v.2 G g]
  apply M.ext
  intro t
  rw [m.1.graph,v.1.graph]
  refine exists_congr fun E => and_congr_right fun h => ?_
  obtain ⟨F,f,rfl⟩ := pi_generated p a h
  rw [←packed_read p _ _ f,←packed_read p _ _ f,y]

theorem unique_product (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : M.sub I M.omega) : ∃! ν, ProductLaw M X Dm μ I ν :=
  ⟨_,product_law ad p s a,fun _ v => product_unique p a v (product_law ad p s a)⟩

end IU8101.FO.Probability
