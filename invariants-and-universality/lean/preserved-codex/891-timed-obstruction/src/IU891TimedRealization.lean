import IU891TimedClient

/-! The accepted terminal histories really exist. Induction only
    concerns a formula over the already constructed model set. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_inj encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get HasBoth Graph Sub MeagerIn Nowhere Thin)
open IU821FO (OpenAt AllOpen Dense Agree InCyl Cyl)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y : M.obj} {n : N M} {u v w : Real M}

open IU891.Ordered
open IU.SmallTests (Probability Prefix Child)
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {j : Γ → N M} {R : Γ → Real M}
variable {W T : Word M} {G H F μ B : M.obj} {i k : N M}

open IU.SmallTests (FirstGood Miss)
open IU882 (Big)
variable {q p e : M.obj}


theorem accepted_child (l : n ≤ W.n) (h : i < n) (hx : MapTo x i.v (bits M))
    (ok : M.mem x (passed W n B)) :
    ∃ y, MapTo y (S i).v (bits M) ∧ M.mem y (passed W n B) := by
  obtain ⟨a,m⟩ := (zf M).miss (passed W n B) x i.v (bits M)
  have z : ∃ v : Real M, ¬ M.mem (encode v) a := by
    by_cases g : M.mem i.v W.tags
    · exact IU881.Freeze.realize ((random_miss l h hx g m).mp ok)
    rw [passed_spec W n B hx,replay_step l h,ite_eq_right g] at ok
    obtain ⟨O,d,e⟩ := ok
    have small : MeagerIn a (bits M) M.omega :=
      avoided (fun y hy => ((m _).mp hy).1)
        ⟨O,d,fun z hz => (missed_child (tll h l) hx m z).mpr (e z hz)⟩
    obtain ⟨v,hv,_⟩ := outside_three small small small
    exact ⟨v,hv⟩
  obtain ⟨v,hv⟩ := z
  have ex : ∃ y, Child y x i.v (encode v) (bits M) ∧ M.mem y (passed W n B) :=
    byContradiction fun no => hv ((m _).mpr ⟨bit_mem v,no⟩)
  obtain ⟨y,⟨j,s,q,_,_⟩,p⟩ := ex
  rw [succ_eq M s] at q
  exact ⟨y,q,p⟩

theorem accepted_history (l : n ≤ W.n) (h : M.mem B (wordLaw W.w n)) :
    ∃ x, M.mem x (histories n) ∧ M.mem x (passed W n B) := by
  have go (i : N M) : i ≤ n → ∃ y, Maps M i.v (bits M) y ∧ M.mem y (passed W n B) := by
    apply D.ind (r:=fun k => k ≤ n → ∃ y, Maps M k.v (bits M) y ∧
      M.mem y (passed W n B)) _ _ _ i
    · have j := Num.norm (V.root M)
      apply D.imp (j.le (Num.const n))
      apply D.ex
      apply D.and
      · unfold Maps; fo
      exact (V.last _).mem (V.const _)
    · intro _
      have z : IU.SmallTests.EmptySet M.empty := M.empty_spec
      exact ⟨_,map_iff.mp (z.map _),passed_root h⟩
    · intro k ih a
      obtain ⟨x,g,p⟩ := ih (le_of_lt (Sle.mp a))
      obtain ⟨y,e,t⟩ := accepted_child l (Sle.mp a) (map_iff.mpr g) p
      exact ⟨y,map_iff.mp e,t⟩
  obtain ⟨x,g,p⟩ := go n (refl n)
  exact ⟨x,arrow_in g,p⟩

/-- A nonempty family of genuine bad tests at an actual terminal
    prefix for every native-null exceptional set. The code table in
    this conclusion is only required to be eligible at the given row. -/
theorem realized_obstruction (ad : AD M) (h : RandomInCategory W T F) :
    ∃ i t, T.site i t ∧
      let n := randIndex W T F i t
      let u := T.par i t
      let H := histories n
      W.cat n ∧ ∀ e, Fair M (fun z => ¬ M.mem (encode z) e) →
        ∃ B, M.mem B (wordLaw W.w n) ∧
          (∃ x, M.mem x H ∧ M.mem x (passed W n B)) ∧
          ∀ x, M.mem x H → M.mem x (passed W n B) →
            ∃ L, MapTo L H (bits M) ∧ Get (eligible W T F i t) x (read M L x) ∧
              (∀ j, Thin (test H u L j) x (bits M) M.omega) ∧
              (∃ j : N M, ∃ v, Get (bank H u L) j.v v ∧ ¬ FirstGood v x e (bits M) M.omega) := by
  obtain ⟨i,t,s,cat,_,_,_,_,_,r⟩ := random_in_category_obstruction ad h
  refine ⟨i,t,s,cat,fun e he => ?_⟩
  obtain ⟨B,hB,_,_,g⟩ := r e he
  refine ⟨B,hB,accepted_history (le_of_lt cat.1) hB,?_⟩
  intro x hx h
  obtain ⟨⟨y,hy⟩,a⟩ := g x hx h
  let H := histories (randIndex W T F i t)
  have m := (eligible_read.mp hy).2.1
  have v : V (base M) (fun _ => y) := V.const y
  let L := graphOn M H (fun _ => y)
  have t₀ : Get (eligible W T F i t) x (read M L x) := by
    rw [show read M L x = y from rd_graph v hx]
    exact hy
  exact ⟨L,map_iff.mpr (maps_graph v fun _ _ => m),t₀,a L t₀⟩

end IU891.Timed
