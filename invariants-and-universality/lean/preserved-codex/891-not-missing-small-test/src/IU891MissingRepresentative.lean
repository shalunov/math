import IU891UniformClient

/-! A code selects a member of the actual output E₀-class on a dense
    intersection. On this intersection a single value determines the class. -/
open IU823FO IU881 IU881.Freeze Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode encode_inj)
open IU.SmallTests (MapTo Get HasBoth MeagerIn Thin ManyThin Probability Prefix
  Large Child Miss OuterNull NullBorel Avoids CountableIn SecondGood VerticalNull CoversSecond)
open IU821FO (AllOpen Dense Borel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Missing
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {μ ν A B G H L R F x y r t p g q : M.obj}
variable {W T : Word M} {i n k b s : N M} {z v w C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {a : Γ → M.obj} {u : Γ → Real M}

def Represents (g : M.obj) (C : Real M) :=
  Borel (reader C) C ∧ ∃ E, Dense E ∧
    ∀ y, AllOpen E y → M.mem (eval (reader C) y).v (read M g (IU882.cls y))

theorem representsD (h : V Δ a) (c : RV Δ u) :
    D Δ (fun d => Represents (a d) (u d)) := by
  unfold Represents
  apply D.and (IU821FO.borelD (readerV c) c)
  apply D.exR
  apply D.and (IU821FO.denseD (RV.view (V.last _)))
  apply IU821FO.allR
  have j := RV.view (V.last Δ.up)
  exact (IU821FO.allOpenD (RV.view (V.last Δ)).up j).imp
    ((evalV (readerV c.up.up) j).v.mem (h.up.up.rd (IU882.vCls j)))

theorem representative (ad : AD M) (hg : Maps M (IU882.Q M) (IU882.Q M) g) :
    ∃ C, Represents g C := by
  let R := fun p => ∃ y r : Real M,
    p = M.ordered y.v r.v ∧ M.mem r.v (read M g (IU882.cls y))
  have dr : D (base M) R := by
    unfold R
    apply D.exR
    apply D.exR
    apply D.and
    · sets881
    exact (RV.view (V.last _)).v.mem
      ((V.const g).rd (IU882.vCls (RV.view (V.last _).up)))
  obtain ⟨S,hS⟩ := sep (cross M (IU882.C M) (IU882.C M)) dr
  have typed : IU821FO.Typed M S := by
    intro p hp
    obtain ⟨y,r,e,_⟩ := ((hS _).mp hp).2
    exact ⟨y,r,e⟩
  have total : IU821FO.Total M S := by
    intro y
    obtain ⟨r,e⟩ := (IU882.q_spec _).mp (hg.2 _ ((IU882.q_spec _).mpr ⟨y,rfl⟩))
    refine ⟨r,(hS _).mpr ⟨in_cross ((IU882.C_spec _).mpr ⟨y,rfl⟩)
      ((IU882.C_spec _).mpr ⟨r,rfl⟩),y,r,rfl,?_⟩⟩
    rw [e]
    exact (IU882.cls_spec _ _).mpr ⟨r,rfl,IU882.E0.refl _⟩
  obtain ⟨G,c,d,h,k,f⟩ := (IU821FO.printed_local_selection_821 M ad S typed total).2
  refine ⟨c,?_⟩
  rw [Represents,reader_eq h]
  refine ⟨h,d,k,fun y hy => ?_⟩
  obtain ⟨j,r,e,v⟩ := ((hS _).mp (f y _ hy (eval_rel h y))).2
  obtain ⟨eq,eq'⟩ := op_inj (M:=M) e
  rw [← Real.ext eq,← Real.ext eq'] at v
  exact v

def Stable (g : M.obj) := Maps M (IU882.Q M) (IU882.Q M) g ∧ diffuse g

theorem fixed_class (h : Stable g) (hr : M.mem v.v (read M g (IU882.cls z))) :
    read M g (IU882.cls z) = IU882.cls v := by
  obtain ⟨a,e⟩ := (IU882.q_spec _).mp (h.1.2 _ ((IU882.q_spec _).mpr ⟨z,rfl⟩))
  rw [e] at hr ⊢
  obtain ⟨r,j,k⟩ := (IU882.cls_spec _ _).mp hr
  rw [Real.ext j]
  exact (IU882.cls_eq _ _).mpr k

theorem rep_meager (h : Stable g) (hc : Represents g C) (ha : M.sub A (bits M))
    (f : ∀ y, M.mem y A → eval (reader C) (decode M y) = w) :
    MeagerIn A (bits M) M.omega := by
  obtain ⟨_,E,l,e⟩ := hc
  obtain ⟨p,jp⟩ := (zf M).join (errorSet E) (levelSet g (IU882.cls w))
  apply (IU.SmallTests.Paste.join_meager (zf M) (error_meager l) (level_meager h.2 _) jp).down
  intro y hy
  apply (jp y).mpr
  by_cases o : AllOpen E (decode M y)
  · right
    have t := e _ o
    rw [f y hy] at t
    exact level_mem.mpr ⟨ha y hy,fixed_class h t⟩
  exact .inl (error_mem.mpr ⟨ha y hy,o⟩)

end IU891.Timed.Missing
