import IU891MissingRow
import IU892BothArms

/-! Force one restriction at its own random coordinate. Earlier children
    are unrestricted. Later appends keep that very same read. -/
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

def clear (b s : N M) (A x : M.obj) := ¬ M.mem (encode (raw b s x)) A

theorem clearD (b s : N M) (A : M.obj) (h : V Δ a) :
    D Δ (fun d => clear b s A (a d)) :=
  ((rowValueV s (h.rd (V.const b.v))).mem (V.const A)).neg

theorem append_clear (old : b < i → clear b s A x)
    (here : i = b → ¬ M.mem (rowValue s y) A) :
    b < S i → clear b s A (snoc i x y) := by
  intro l
  rcases ltS.mp l with rfl | lt
  · unfold clear raw
    rw [snoc_last]
    exact here rfl
  · unfold clear raw
    rw [snoc_read _ _ lt]
    exact old lt

theorem coordinate_step (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (tag : M.mem b.v W.tags) (c : CountableIn A M.omega)
    (hi : i < k) (hx : MapTo x i.v (bits M)) (old : b < i → clear b s A x)
    (ih : ∀ y, Maps M (S i).v (bits M) y → (b < S i → clear b s A y) → M.mem y B) :
    IU.SmallTests.Step (schedule W k μ) B x i.v (bits M) M.omega := by
  obtain ⟨e,m⟩ := (zf M).miss B x i.v (bits M)
  have miss (y : M.obj) (hy : M.mem y e) : i = b ∧ M.mem (rowValue s y) A := by
    obtain ⟨bit,no⟩ := (m y).mp hy
    have h := Uniform.append_child hx bit
    by_contra neg
    exact no ⟨_,h,ih _ (map_iff.mp (Uniform.child_data hx h).1)
      (append_clear old (fun eq a => neg ⟨eq,a⟩))⟩
  by_cases coin : M.mem i.v W.tags
  · have ne := IU892Transfer.prob_tag (zf M) (omega M) (as_probability (graph_cantor M) hm.1)
    refine ⟨μ,e,schedule_read.mpr ⟨hi,(ite_eq_left coin).symm⟩,m,.inr ⟨ne,?_⟩⟩
    apply native_outer_null M μ hm e (fun y hy => ((m y).mp hy).1)
    by_cases here : i = b
    · exact (row_avoids ad c s).mono fun _ h a => h (miss _ a).2
    · exact (fair_true M).mono fun _ _ a => here (miss _ a).1
  · obtain ⟨q,_,empty⟩ := IU.SmallTests.Paste.vacant (zf M) (bits M) M.omega
    refine ⟨M.empty,e,schedule_read.mpr ⟨hi,(ite_eq_right coin).symm⟩,m,
      .inl ⟨M.empty_spec,empty.down ?_⟩⟩
    intro y hy
    exact (coin (by rw [(miss y hy).1]; exact tag)).elim

theorem row_large (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (tag : M.mem b.v W.tags) (lt : b < k) (c : CountableIn A M.omega) (s : N M) :
    Large (schedule W k μ) k.v (cut M (histories k) (clear b s A)) (bits M) M.omega := by
  let P := schedule W k μ
  let U := cut M (histories k) (clear b s A)
  obtain ⟨B,ht,ends⟩ := IU.SmallTests.tower_exists (zf M) (omega M) k.ok P U (bits M)
  have root : ∀ x, Maps M (0 : N M).v (bits M) x →
      (b < 0 → clear b s A x) → M.mem x B := by
    refine backwards (r:=fun i => ∀ x, Maps M i.v (bits M) x →
      (b < i → clear b s A x) → M.mem x B) ?_ ?_ ?_ (zle k)
    · intro Γ₁ Δ₁ d hd
      apply D.all
      apply D.imp
      · unfold Maps
        sets881
        · exact hd.up.up.up
        · exact hd.up.up
      exact (((Num.const b).lt hd.up).imp (clearD b s A (V.last _))).imp
        ((V.last _).mem (V.const B))
    · intro x hx h
      exact (ends x (map_iff.mpr hx)).mpr ((mem_cut _ (clearD b s A (V.root M)) _).mpr
        ⟨Uniform.member.mpr (map_iff.mpr hx),h lt⟩)
    · intro i hi ih x hx old
      exact (ht i.v x hi (map_iff.mpr hx)).mpr
        (coordinate_step ad hm tag c hi (map_iff.mpr hx) old ih)
  have zeroM : MapTo M.empty (0 : N M).v (bits M) :=
    IU.SmallTests.EmptySet.map (show IU.SmallTests.EmptySet M.empty from M.empty_spec) _
  exact ⟨B,ht,⟨M.empty,M.empty_spec,root M.empty (map_iff.mp zeroM)
    (fun h => (lt0 b h).elim)⟩,ends⟩

theorem row_avoids_countable (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (tag : M.mem b.v W.tags) (lt : b < k) (s : N M) :
    Avoids (schedule W k μ) k.v (rowGraph k b s) (bits M) M.omega := by
  intro a _ c
  refine ⟨_,row_large ad hm tag lt c s,fun x hx => ?_⟩
  change M.mem x (cut M (histories k) (clear b s a)) ↔ _
  rw [mem_cut _ (clearD b s a (V.root M)),and_iff_right (Uniform.member.mpr hx)]
  have r := row_get hx b s
  refine ⟨fun h => ⟨_,r,h⟩,?_⟩
  rintro ⟨v,g,h⟩
  rwa [(row_map k b s).single g r] at h

end IU891.Timed.Missing
