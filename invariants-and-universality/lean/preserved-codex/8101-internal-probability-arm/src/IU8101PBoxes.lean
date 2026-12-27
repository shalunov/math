import IU8101PDecode
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R I G μ : M.obj}

def Factors (M : Model.{u}) (X Dm I G : M.obj) :=
  On M M.omega G ∧
  (∀ i : N M, Event (space M (read M X i.v) (read M Dm i.v)) (read M G i.v)) ∧
  ∀ i : N M, ¬ M.mem i.v I → read M G i.v = read M X i.v

def rect (M : Model.{u}) (X I G : M.obj) (n : N M) :=
  Chart.part M (Part M X I) fun x => ∀ i : N M, i < n → M.mem i.v I →
    M.mem (read M x i.v) (read M G i.v)

theorem rect_spec (X I G : M.obj) (n : N M) (x : M.obj) :
    M.mem x (rect M X I G n) ↔ M.mem x (Part M X I) ∧
      ∀ i : N M, i < n → M.mem i.v I → M.mem (read M x i.v) (read M G i.v) := by
  apply Chart.part_spec
  apply D.allN
  have i := Num.norm (V.last (base M))
  exact (i.lt (Num.const _)).imp ((i.v.mem (V.const _)).imp
    (((V.root M).up.rd i.v).mem ((V.const _).rd i.v)))

def coordinate (p : Codes M X Dm C R) (i : N M) (hi : M.mem i.v I) :
    Chart.Continuous (piChart M X Dm I) (space M (read M X i.v) (read M Dm i.v)) where
  map := fun x => ⟨_,((mem_part _ _ _ _).mp x.property).2 _ hi⟩
  raw := fun x => read M x i.v
  defn := fun v => v.rd (V.const _)
  correct := fun _ => rfl
  mod := fun x k => ⟨plus (S i) k,fun y h => (p.atCoord i).dist.antitone
    (((mem_part _ _ _ _).mp x.property).2 _ hi) (((mem_part _ _ _ _).mp y.property).2 _ hi)
    (leQ _ _) (h i hi (Sle.mp (leP _ _)))⟩

theorem rect_borel (p : Codes M X Dm C R) (g : Factors M X Dm I G) (n : N M) :
    Event (piChart M X Dm I) (rect M X I G n) := by
  apply event_cut (B:=piChart M X Dm I) (P:=fun x => ∀ i : N M, i < n → M.mem i.v I →
    M.mem (read M x i.v) (read M G i.v))
  apply test_all
  · exact fun i v => (i.lt (Num.const _)).imp ((i.v.mem (V.const _)).imp
      ((v.rd i.v).mem ((V.const _).rd i.v)))
  intro i
  apply (test_const _ _).imp
  by_cases hi : M.mem i.v I
  · apply (test_const _ _).imp
    exact test_of_borel (((V.root M).rd (V.const _)).mem (V.const _))
      ((coordinate p i hi).preimage (g.2.1 i).2)
  exact (test_const _ True).congr (fun _ => iff_of_true trivial (fun b => (hi b).elim))

def codedRows (M : Model.{u}) (X Dm C G : M.obj) :=
  tab M M.omega fun i => coded M (read M X i) (read M Dm i) (read M C i) (read M G i)

theorem codedRows_spec (X Dm C G : M.obj) :
    On M M.omega (codedRows M X Dm C G) ∧ ∀ i, M.mem i M.omega →
      read M (codedRows M X Dm C G) i =
        coded M (read M X i) (read M Dm i) (read M C i) (read M G i) := by
  apply tab_spec
  have x := (V.const X).rd (V.root M)
  have d := (V.const Dm).rd (V.root M)
  have c := (V.const C).rd (V.root M)
  apply vPart (vImage x d c)
  exact (pointV x.up.up d.up.up c.up.up (V.last _)).mem ((V.const G).rd (V.root M)).up.up

theorem codedRows_maps (p : Codes M X Dm C R) (g : Factors M X Dm I G) :
    IU882.Maps M M.omega (ActualBorel M) (codedRows M X Dm C G) := by
  refine ⟨(codedRows_spec _ _ _ _).1,fun i h => ?_⟩
  rw [(codedRows_spec _ _ _ _).2 _ h]
  exact coded_native (p.atCoord ⟨i,h⟩) (g.2.1 ⟨i,h⟩)

theorem codedRows_weights (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (g : Factors M X Dm I G) :
    weights M (bank M X Dm C μ) (codedRows M X Dm C G) = weights M μ G := by
  apply On.ext (weights_spec _ _).1 (weights_spec _ _).1
  intro i h
  rw [(weights_spec _ _).2 _ h,(weights_spec _ _).2 _ h,(codedRows_spec _ _ _ _).2 _ h]
  exact ((bank_product ad p s).2.1 ⟨i,h⟩).2.2 _ (g.2.1 ⟨i,h⟩)

theorem rect_back (p : Codes M X Dm C R) (a : M.sub I M.omega)
    (g : Factors M X Dm I G) (n : N M) :
    back M (supported M X Dm C) (projection M X Dm C I) (rect M X I G n) =
    TapeMeet M (supported M X Dm C) (block M (codedRows M X Dm C G) 0 n) := by
  apply M.ext
  intro z
  rw [back_spec (proj_internal _ _ _ _),tapeMeet_spec]
  apply and_congr_right
  intro h
  obtain ⟨t,r⟩ := (supported_spec _ _ _ _).mp h
  rw [rect_spec,block_spec,and_iff_right t,and_iff_right (proj_mem p a h)]
  have u := (unpack_spec M X Dm C M.omega z).2
  have b := ((mem_part _ _ _ _).mp (support_decode p h).1).2
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [zp,(codedRows_spec _ _ _ _).2 _ i.ok,coded_spec,and_iff_right (r i),←u i i.ok]
  unfold projection
  by_cases hi : M.mem i.v I
  · rw [imp_iff_right hi,(rest_spec _ _ _).2 _ hi]
  rw [g.2.2 i hi]
  exact iff_of_true (fun t => (hi t).elim) (b _ i.ok)

def ProductLaw (M : Model.{u}) (X Dm μ I ν : M.obj) :=
  ChartLaw (piChart M X Dm I) ν ∧
    ∀ G, Factors M X Dm I G → ∀ n : N M,
      read M ν (rect M X I G n) = prod M (weights M μ G) n

theorem product_law (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (a : M.sub I M.omega) : ProductLaw M X Dm μ I (arrayLaw M X Dm C μ I) := by
  refine ⟨array_probability ad p s a,fun G g n => ?_⟩
  have b := block_product ad (bank_rows p s) (codedRows_maps p g) n
  have h := support_full ad p s
  rw [array_read _ _ (rect_borel p g n),rect_back p a g,meet_full ((bank_rows p s).law ad) b.1 h.1 h.2,
    b.2,codedRows_weights ad p s g]

end IU8101.FO.Probability
